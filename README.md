# Depth-four uniform spiders: Palomar snapshot

This MIT-licensed snapshot contains the Lean 4 proof and the small, standalone Palomar statement. The graph has one centre and (m) four-edge arms. For (1\le r\le\lfloor(m+1)/2\rfloor), every intersecting family of independent (r)-sets is bounded by the full star of any specified leaf. A full star attains the bound. There are no claims about arbitrary spiders, strict uniqueness, or larger ranks.

The underlying proof separates the rooted and unrooted parts of a compressed family, applies an intersecting-family bound in paired endpoint layers, and counts the exact fibres over each endpoint projection. Nagy's paired-set bound and the Fuentes–Kamat result precede this work. For the graph proof and citations, see the [public v1.0.0 archive](https://doi.org/10.5281/zenodo.24979257).

Author and maintainer: [thriller1982](https://github.com/thriller1982), [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X). AI assistance was used.

Technical note: the intentional statement placeholder in `Challenge.lean` is separate from the proof; `Solution.lean` and the proof development contain no placeholders.

License for the entire snapshot: [MIT](LICENSE).
