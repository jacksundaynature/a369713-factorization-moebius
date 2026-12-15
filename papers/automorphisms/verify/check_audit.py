"""check_audit: hygiene of this folder (not mathematics).
  (1) no file of the folder contains an absolute local path ('/Users/', '/home/',
      'C:\\') or an e-mail address pattern;
  (2) every check_*.py starts with a docstring saying what it checks;
  (3) the folder is smaller than 2 MB.
"""
import re
from pathlib import Path
from common import emit

ROOT = Path(__file__).resolve().parents[1]
bad = []
size = 0
mail = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
for p in ROOT.rglob("*"):
    if not p.is_file() or "__pycache__" in p.parts:
        continue
    size += p.stat().st_size
    t = p.read_text(errors="replace")
    for pat in ("/Users/", "/home/", "C:\\"):
        if pat in t and p.name != "check_audit.py":
            bad.append([str(p.relative_to(ROOT)), pat])
    if mail.search(t) and p.name != "check_audit.py":
        bad.append([str(p.relative_to(ROOT)), "e-mail-like string"])
doc_ok = all(p.read_text().lstrip().startswith('"""')
             for p in (ROOT / "verify").glob("check_*.py"))
ok = not bad and doc_ok and size < 2_000_000
emit("audit", ok, {"problems": bad, "docstrings": doc_ok, "folder_bytes": size})
