"""Pass 3: address-size-32 (`67`) twins of the bit-count memory runs (`Model/Forms/BitCount/Exec.lean`,
section "Any source operand (memory)"). Usage: python3 bc67.py Exec.lean > BODY. Substitutions:
hadr = 0 -> hadr = 0x67#8; the operand read `hrd` at p4 = true (`... seg false` -> `... seg true`);
select_segment_register_pf -> select_segment_register_pf67; macro names bcm_ -> bcm67_; theorem
names *_exec_run -> *_exec_run_67."""
import re, sys
text = open(sys.argv[1]).read()
start = text.index("set_option hygiene false in\n/-- `bc_zc_exec` with the operand read `hrd`. -/")
end = text.index("end KrakenRefinement.Model.BitCount")
t = text[start:end]
t = t.replace("(hadr : _get_prefixes_adr pf = 0)", "(hadr : _get_prefixes_adr pf = 0x67#8)")
n = t.count("true false seg false\n")
t = t.replace("true false seg false\n", "true false seg true\n")
t = t.replace("select_segment_register_pf hseg hadr", "select_segment_register_pf67 hseg hadr")
t = re.sub(r'"bcm_(\w+)"', r'"bcm67_\1"', t)
t = re.sub(r"(?m)^(\s*)bcm_(\w+)_exec", r"\1bcm67_\2_exec", t)
t = re.sub(r"\b(\w+_m(?:64|32|16)_exec_run)\b", r"\1_67", t)
sys.stderr.write(f"hrd sites: {n}\n")
print(t.rstrip())
