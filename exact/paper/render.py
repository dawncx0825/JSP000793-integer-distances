"""Rebuild the article with typst 0.15.2 and Libertinus Serif."""
from pathlib import Path
import typst

root = Path(__file__).resolve().parent
typst.compile(str(root / "disk.typ"), output=str(root / "disk.pdf"))
