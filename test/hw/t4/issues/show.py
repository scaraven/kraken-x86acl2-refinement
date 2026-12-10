"""Print, per case of a RunT4.lean output (JSON lines), the executed model's and Kraken's outcome:
the model's result under the choice `trivial` (completes with the bytes it wrote, one per entry, or its error)
and whether Kraken's step fails. Usage: python3 -I show.py OUT.jsonl"""
import json, sys

for line in open(sys.argv[1]):
    v = json.loads(line)
    m = v["model"]["trivial"]
    if m.get("ok"):
        mem = ", ".join(f"byte {a} := {n:#04x}" for a, n in m.get("mem", []))
        model = f"completes, rip {m['rip']}, writes {mem or 'nothing'}"
    else:
        model = f"faults: {m.get('err')}"
    kr = "fails" if v["kraken"]["fails"] else "completes"
    print(f"{v['case']}\t{v['code'][1]}\tkraken {kr}\tmodel {model}")
