#!/usr/bin/env python3
"""Merge per-shard wins from downloaded artifacts into farm_out/."""
import json, glob, os

os.makedirs("farm_out", exist_ok=True)

# --- diagnostics: what did the download step actually put on disk? ----------
# These go into farm_out/collect_diag.txt, which is published to the
# farm-results branch, so we can read them even though job logs are 403.
_diag = []


def _say(line):
    _diag.append(str(line))
    print(line)


_say("CWD %s" % os.getcwd())
for _root, _dirs, _files in os.walk("."):
    if _root.count(os.sep) > 2 or _root.startswith("./.git"):
        continue
    _say("DIR %s files: %s" % (_root, sorted(_files)[:20]))

# NOTE: actions/upload-artifact@v4 uploads the CONTENTS of the named path
# (not the folder itself), and download-artifact with merge-multiple:true
# flattens them into the target directory. So each shard's file lands as
# all-wins/<file>, not all-wins/<shard>/<file> - hence we flatten:
def _all_files(pattern):
    return sorted(glob.glob(pattern)) + sorted(glob.glob(pattern.replace("all-wins/", "all-wins/*/")))


wins = {}
for p in _all_files("all-wins/wins.json"):
    try:
        wins.update(json.load(open(p)))
        _say("wins file %s -> %d entries" % (p, len(wins)))
    except Exception as e:
        _say("wins file %s FAILED: %s %s" % (p, type(e).__name__, str(e)[:100]))
json.dump(wins, open("farm_out/wins.json", "w"), indent=1)
print("total winning puzzles:", len(wins))

# merge per-puzzle optimality certificates from our CP-SAT engine
# NOTE: the engine writes cpsat_wins_certs.json and the staging step copies the
# file under its ORIGINAL name, so the artifact contains "cpsat_wins_certs.json",
# not "certs.json". Looking only for certs.json silently produced header-only
# farm_out/certs.csv for every run until the diagnostics caught it.
certs = {}
found = []
for _name in ("certs.json", "cpsat_wins_certs.json"):
    found += _all_files("all-wins/" + _name)
found = sorted(set(found))
_say("certs candidates: %s" % found)
for f in found:
    try:
        data = json.load(open(f))
        _say("  certs file %s -> %s" % (f, len(data) if isinstance(data, dict) else type(data)))
        certs.update(data)
    except Exception as e:
        _say("  certs file %s FAILED: %s %s" % (f, type(e).__name__, str(e)[:100]))
json.dump(certs, open("farm_out/certs.json", "w"), indent=1)
nproven = sum(1 for c in certs.values() if isinstance(c, dict) and c.get("proven_optimal"))
print(f"certificates: {len(certs)} puzzles, {nproven} PROVEN-OPTIMAL")

# merge R-line candidate files from all shards
with open("farm_out/cand_R.txt", "w") as out:
    for f in _all_files("all-wins/out_*.txt"):
        try:
            out.write(open(f).read())
        except Exception:
            pass

# wins.csv for the databank importer (program = JSON list, string ops)
with open("farm_out/wins.csv", "w") as f:
    f.write("id,length,program\n")
    for pid, prog in wins.items():
        js = json.dumps(prog, separators=(",", ":"))
        f.write('%s,%d,"%s"\n' % (pid, len(prog), js.replace('"', '""')))
print("wins.csv rows:", len(wins))

# flat certificate summary for the repo
with open("farm_out/certs.csv", "w") as f:
    f.write("id,proven_optimal,status,bound,obj,universe\n")
    for pid, c in sorted(certs.items()):
        if not isinstance(c, dict):
            continue
        f.write("%s,%s,%s,%s,%s,%s\n" % (
            pid, c.get("proven_optimal"), c.get("status"), c.get("bound"),
            c.get("obj"), c.get("universe")))
print("certs.csv rows:", len(certs))

# publish the diagnostics next to the results so they are readable without
# access to the (admin-only) job logs
with open("farm_out/collect_diag.txt", "w") as f:
    f.write("\n".join(_diag) + "\n")
