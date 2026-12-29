"""Independent check of one pair (case, types), see README.md: write a plain CNF (parity constraints as
chains of XOR gates), solve it with CaDiCaL writing a DRAT proof, and check the proof with drat-trim.
Set CADICAL and DRAT_TRIM to the two programs if they are not on the PATH.

usage: python3 certify.py case types mode
  mode = sub  : class-only model (classes.py)
  mode = full : full model (model.py)
  python3 certify.py 22,3,3,3,3,3,3,3,3,3 1,1,1,1,3 full"""
import sys, subprocess, time, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from classes import solve
CADICAL = os.environ.get("CADICAL", "cadical")
DRAT_TRIM = os.environ.get("DRAT_TRIM", "drat-trim")
case = [int(x) for x in sys.argv[1].split(",")]
types = [int(x) for x in sys.argv[2].split(",")]
mode = sys.argv[3]
extra = sys.argv[4:]
tag = f"{mode}_{'_'.join(map(str, case))}__{'_'.join(map(str, types))}" + ("_" + "_".join(extra).replace("-", "").replace(",", "") if extra else "")
work = os.environ.get("CERT_DIR", "/tmp/cert")
cnf, drat = f"{work}/{tag}.cnf", f"{work}/{tag}.drat"
os.makedirs(work, exist_ok=True)
if mode == "sub":
    solve(case[1:], types, cnf_path=cnf, n=10)
else:
    subprocess.run([sys.executable, os.path.join(HERE, "model.py"), "10", ",".join(map(str, case)), "--types",
                    ",".join(map(str, types)), "--cnf", cnf] + extra, check=True, capture_output=True)
t0 = time.time()
r = subprocess.run([CADICAL, "-q", cnf, drat], capture_output=True, text=True)
solve_s = time.time() - t0
status = r.returncode  # 20 = UNSAT, 10 = SAT
res = {"case": case, "types": types, "mode": mode, "extra": extra, "cadical": {10: "SAT", 20: "UNSAT"}.get(status, str(status)),
       "solve_s": round(solve_s, 1), "proof_MB": round(os.path.getsize(drat) / 1e6, 1) if os.path.exists(drat) else 0}
if status == 20:
    t0 = time.time()
    d = subprocess.run([DRAT_TRIM, cnf, drat, "-t", "20000"], capture_output=True, text=True)
    res["drat"] = "VERIFIED" if "s VERIFIED" in d.stdout else ("FAILED: " + d.stdout[-300:])
    res["check_s"] = round(time.time() - t0, 1)
for f in (cnf, drat):
    if os.path.exists(f):
        os.remove(f)
print(json.dumps(res), flush=True)
