"""Run both proofs without third-party dependencies. Python >= 3.10."""
from pathlib import Path
import runpy
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
for check in ("certify", "gap"):
    runpy.run_module(check, run_name="__main__")
