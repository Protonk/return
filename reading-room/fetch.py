"""Populate the reading room with the editions cited in README.md."""

import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile


PAPERS = (
    (
        "1982-shanks-squfof.pdf",
        "https://homes.cerias.purdue.edu/~ssw/shanks.pdf",
        "8233d4d8fc4eb3b15e878c37937f38ec597041c1ed6e85a3950af40e3a20a010",
    ),
    (
        "1975-morrison-brillhart-factoring-f7.pdf",
        "https://web.archive.org/web/20250721085945id_/https://www.ams.org/journals/mcom/"
        "1975-29-129/S0025-5718-1975-0371800-5/S0025-5718-1975-0371800-5.pdf",
        "ceab3b0e80dad2106278bd75a08c564b51ef0ca48cea0953d622e050730851c0",
    ),
    (
        "2008-gower-wagstaff-square-form-factorization.pdf",
        "https://homes.cerias.purdue.edu/~ssw/squfof.pdf",
        "51f8133c24f8796caa234781caab2c2c80bf56077a5c4247499fffb8bedde516",
    ),
    (
        "1982-lenstra-regulators-class-numbers.pdf",
        "https://public.csusm.edu/ssharif/crypto/Lenstra82-QuadraticRegulators.pdf",
        "52cb06558c2efc901f5ed293497cd549eed231b0aa0a598cd8b1e634779eaab8",
    ),
    (
        "1988-buchmann-williams-principal-ideal-class.pdf",
        "https://web.archive.org/web/20250902124246id_/http://electronicsandbooks.com/edt/"
        "manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1988_v050_n182/2008625.pdf",
        "9823a6fd160bd9efcabb18482ac8523cc6efd7a628255b527783e977b6c6419d",
    ),
    (
        "2010-fontein-infrastructure.pdf",
        "https://arxiv.org/pdf/0809.1685v3",
        "465d80880ca28983a01c3066f19b4770989eedb149ea08aa8faec4e1294a3ac5",
    ),
    (
        "2026-zhang-dirichlet-grh.pdf",
        "https://hexagonmath.org/pdf/2611.00809v2",
        "81b11a64cb4d1085a1ad91231febde6b0cceb290492db79228ae685335842a22",
    ),
    (
        "2026-rubinstein-shortened-proof.pdf",
        "https://hexagonmath.org/pdf/2611.01258v2",
        "db1f9fa83760716a9b9243a7f770fb2337f91711f2cebe487d0b3faa7fbf9cfc",
    ),
    (
        "2015-belabas-friedman-dedekind-residue.pdf",
        "https://www.math.u-bordeaux.fr/~kbelabas/research/residue-mcom2843.pdf",
        "c11870cb13580ab071e1690ee2a779c08c6df158511d1810a6bcd0a03d7d2f18",
    ),
    (
        "2024-bian-et-al-real-quadratic-class-groups.pdf",
        "https://lucant.org/papers/2023/230123-Booker.pdf",
        "1d89543d8721583f6b2a6ef484f667e3f89421d984e3f0e5d27de0f741ed27dd",
    ),
    (
        "1979-lagarias-montgomery-odlyzko-least-prime-ideal.pdf",
        "https://web.archive.org/web/20240414004753id_/https://deepblue.lib.umich.edu/"
        "bitstream/handle/2027.42/46605/222_2005_Article_BF01390234.pdf?sequence=1",
        "27e6d48c44781370ba02145e765a040775486966f031793c63efd996922b5726",
    ),
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch(directory, name, url, expected):
    destination = directory / name
    if destination.is_file() and digest(destination) == expected:
        print(f"Verified {name}")
        return
    with NamedTemporaryFile(dir=directory, delete=False) as download:
        temporary = Path(download.name)
    try:
        subprocess.run([
            "curl", "--fail", "--location", "--silent", "--show-error", "--retry", "2",
            "--max-time", "120", "--output", str(temporary), url,
        ], check=True)
        if digest(temporary) != expected:
            raise ValueError(f"{name} from {url} differs from the indexed edition")
        temporary.replace(destination)
        print(f"Downloaded {name}")
    finally:
        temporary.unlink(missing_ok=True)


if __name__ == "__main__":
    papers = Path(__file__).resolve().parent / "papers"
    papers.mkdir(exist_ok=True)
    try:
        for entry in PAPERS:
            fetch(papers, *entry)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
