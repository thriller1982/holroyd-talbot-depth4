module

public import Proof

public section

namespace Spider

/-- For every rank in the non-strict Holroyd–Talbot range, any intersecting
family is bounded by the full star of any specified leaf. The star itself is
intersecting, since its members contain that leaf by the membership clause. -/
theorem full_leaf_star_bound {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (F : List (VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    ∃ S : List (VertexSet m), S.Nodup ∧
      (∀ A : VertexSet m, A ∈ S ↔ IndependentSet A ∧ vertexCard A = r ∧ A (.leaf j)) ∧
      F.length ≤ S.length := by
  exact ⟨vertexStar r (.leaf j), vertexStar_nodup r (.leaf j),
    vertexStar_mem r (.leaf j), graph_holroydTalbot hm hr hbound F hF hind hinter j⟩

end Spider
