"""Small source parsers shared by the repository audit scripts."""
from pathlib import Path
import re

def lean_code(text: str) -> str:
    """Remove nested Lean comments and strings while preserving newlines."""
    out, i, depth = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == "/-": depth += 1; out.extend("  "); i += 2
            elif pair == "-/": depth -= 1; out.extend("  "); i += 2
            else: out.append("\n" if text[i] == "\n" else " "); i += 1
        elif pair == "/-": depth = 1; out.extend("  "); i += 2
        elif pair == "--":
            end = text.find("\n", i)
            if end < 0: end = len(text)
            out.extend(" " * (end-i)); i = end
        elif text[i] == '"':
            out.append(" "); i += 1
            while i < len(text):
                if text[i] == "\\": out.extend("  "); i += 2
                elif text[i] == '"': out.append(" "); i += 1; break
                else: out.append("\n" if text[i] == "\n" else " "); i += 1
        else: out.append(text[i]); i += 1
    if depth: raise ValueError("Unterminated Lean block comment")
    return "".join(out)

def tex_code(text: str) -> str:
    return re.sub(r"(?<!\\)%[^\n]*", "", text)

def imports(path: Path) -> list[str]:
    return re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)", lean_code(path.read_text()))
