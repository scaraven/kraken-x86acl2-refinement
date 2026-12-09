"""mkfile.py OLD NEW_MODULE_PATH 'doc' NAMES...: write the any-address file."""
import re, sys, subprocess, os
old, new, doc = sys.argv[1], sys.argv[2], sys.argv[3]
names = sys.argv[4:]
pre = ''
if names and names[0].startswith('@'):
    pre = open(names[0][1:]).read() + '\n'
    names = names[1:]
src = open(old).read()
here = os.path.dirname(__file__)
body = subprocess.run([sys.executable, '-I', os.path.join(here, 'xform.py'), old] + names,
                      capture_output=True, text=True, check=True).stdout
mod = old.replace('/', '.').removesuffix('.lean')
opens = [l for l in src.splitlines() if l.startswith('open ')]
ns = re.search(r'^namespace (\S+)', src, re.M).group(1)
hdr = f"import {mod}\nimport KrakenRefinement.Sim.Lib.AddrAny\n\n/-!\n{doc}\n-/\n\n"
hdr += "\n".join(opens) + f"\nopen {ns} KrakenRefinement.Sim.NarrowMem\n\nnamespace KrakenRefinement.Sim.AddrAny\n\n"
open(new, 'w').write(hdr + pre + body.rstrip() + "\n\nend KrakenRefinement.Sim.AddrAny\n")
