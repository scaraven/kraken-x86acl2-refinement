# usage: p4_mkh.sh OUT SRC...   (run from the worktree root)
T=$(dirname "$0")/p4_any32.py
out=$1; shift
{ for f in "$@"; do echo "import ${f%.lean}" | sed 's#/#.#g'; done; echo "import KrakenRefinement.Sim.Lib.AddrAny32"; echo; echo "/-!"; echo "DOC"; echo "-/"; echo; echo "open Kraken (Labels label? gotSlot? label! gotSlot!)"; cat "$@" | grep -h "^open " | grep -v "^open Kraken (" | sort -u; echo "open KrakenRefinement.Sim.Addr32 KrakenRefinement.Model.Addr32"; echo; echo "namespace KrakenRefinement.Sim.AddrAny"; echo; python3 -I $T "$@"; echo "end KrakenRefinement.Sim.AddrAny"; } > $out
