# Review / 审查

## Mathematical statements

1. **Real graph model:** the vertex type is one centre and four positions on every indexed arm. The declared edges are exactly the four edges on each arm. The state-to-vertex encoding is injective and onto independent vertex sets, preserves cardinality, and neither removes nor adds any family assumption.
2. **Compression:** injective replacements only take vacant image positions. All three compression steps preserve size, rank and intersection. A bounded integer potential establishes closure. In the rooted projection the common empty arm exists even at $m=2r-1$. Unrooted projection discards common internal vertices without adding a common projected point.
3. **Paired endpoints:** both nonempty projection layers are counted; zero endpoints cannot occur in the normalized families. The pure-seat layer theorem counts sample indices, not distinct sample sets, so duplicated templates at $s=0$ are legitimate. The scope overlaps Nagy and Fuentes–Kamat as documented in the literature audit.
4. **Exact comparison:** the proof compares each projection to its uncompressed completions, with identical fibre sizes within a layer. The two star slices share the same fixed leaf and are disjoint by centre membership. The graph theorem includes rank one and explicitly verifies attainment. The distinction between maximal and maximum independent sets is preserved.

## Machine and scope checks

- The final graph theorem and each principal stage are listed in `Audit.lean`.
- The raw-graph checker, implemented independently of the Lean arm representation, confirms small instances and a genuine outside-range failure. No finite search is a premise of the general theorem.
- Private working notes and generated caches are not part of the archive. Published pseudonym and ORCID must match across paper, citation and archive metadata.
- See `BUILD-RESULTS.md` for the measured Windows run and `LITERATURE-AUDIT.md` for limitations of the novelty search.

