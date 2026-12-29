"""The search described in README.md: for every case and every multiset of types, first the class-only model
(classes.py), and if that has a solution, the full model (model.py). Uses CryptoMiniSat (pip install pycryptosat).

usage: python3 pipeline.py n T_class T_full part parts
  python3 pipeline.py 10 900 3600 0 1    all 194 pairs for 10 symbols (about an hour on one core)
  python3 pipeline.py 6 600 1200 0 1     the same for 6 symbols, where solutions exist
One JSON line per pair; "sub" is the class-only answer, "full" the full model's."""
import os, sys, time, json, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from cases import cases
from placetypes import types
from classes import solve
n, Ts, Tf, part, parts = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
off = sys.argv[sys.argv.index("--off") + 1] if "--off" in sys.argv else None
jobs = [(c, t) for c in cases(n) for t in types(c, n)]
for k, (c, t) in enumerate(jobs):
    if k % parts != part:
        continue
    t0 = time.time()
    sat, _ = solve(list(c[1:]), list(t), Ts, n=n)
    sub = "SAT" if sat else ("UNSAT" if sat is False else "UNKNOWN")
    rec = {"case": c, "types": t, "sub": sub, "sub_s": round(time.time() - t0, 1)}
    if sub != "UNSAT":
        cmd = [sys.executable, os.path.join(HERE, "model.py"), str(n), ",".join(map(str, c)), "--types",
               ",".join(map(str, t)), "--time", str(Tf)] + (["--off", off] if off else [])
        t0 = time.time()
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=Tf + 600).stdout
        res = [l for l in out.splitlines() if l.startswith("RESULT")]
        rec["full"] = res[0] if res else "ERROR " + out[-200:]
        rec["full_s"] = round(time.time() - t0, 1)
        if res and "SAT " in res[0] and "UNSAT" not in res[0]:
            rec["solution"] = out.splitlines()[-1]
    print(json.dumps(rec), flush=True)
print("DONE", flush=True)
