module

public import Init

@[expose] public section

/-! # Depth-four uniform spider: statement

The m arms are four-edge paths with a common centre and otherwise distinct vertices.

A duplicate-free list represents a finite family; vertex subsets are unrestricted predicates.

The rank is the number of vertices selected in the complete, duplicate-free vertex enumeration. -/

namespace PairSeat

def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ

def total (xs : List α) (weight : α → Nat) : Nat :=
  (xs.map weight).sum

noncomputable def indicator (p : Prop) : Nat := by
  classical exact if p then 1 else 0

noncomputable def count (xs : List α) (p : α → Prop) : Nat := total xs (fun x => indicator (p x))

structure Listing (α : Type) where
  items : List α
  nodup : items.Nodup
  full : ∀ a, a ∈ items

def CountingPair (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

end PairSeat

namespace Spider

open PairSeat (indices Listing CountingPair count)

inductive Vertex (m : Nat) where
  | centre
  | a (i : Fin m)
  | b (i : Fin m)
  | c (i : Fin m)
  | leaf (i : Fin m)
  deriving DecidableEq, Repr

def Edge : Vertex m → Vertex m → Prop
  | .centre, .a _ => True
  | .a _, .centre => True
  | .a i, .b j => i = j
  | .b i, .a j => i = j
  | .b i, .c j => i = j
  | .c i, .b j => i = j
  | .c i, .leaf j => i = j
  | .leaf i, .c j => i = j
  | _, _ => False

inductive Position where
  | first | second | third | last
  deriving DecidableEq

def Position.listing : Listing Position where
  items := [.first, .second, .third, .last]
  nodup := by decide
  full := by intro x; cases x <;> decide

def armVertex (p : Fin m × Position) : Vertex m :=
  match p.2 with
  | .first => .a p.1
  | .second => .b p.1
  | .third => .c p.1
  | .last => .leaf p.1

def vertices (m : Nat) : List (Vertex m) :=
  .centre :: (CountingPair (indices m) Position.listing.items).map armVertex

abbrev VertexSet (m : Nat) := Vertex m → Prop

def IndependentSet (S : VertexSet m) : Prop := ∀ u v, S u → S v → ¬ Edge u v

noncomputable def vertexCard (S : VertexSet m) : Nat := count (vertices m) S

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
  sorry

end Spider
