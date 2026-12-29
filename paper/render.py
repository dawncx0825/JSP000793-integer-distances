"""Run in paper/ with Python and typst 0.15.2."""
from pathlib import Path
import typst

here = Path(__file__).resolve().parent
typst.compile(str(here / "distances.typ"), output=str(here / "distances.pdf"))
