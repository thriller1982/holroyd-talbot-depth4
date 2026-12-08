import Spider.Theorem

namespace Spider
open Config
open PairSeat (Listing CountingPair indices mem_indices nodup_indices length_indices
  mem_countingPair nodup_countingPair nodup_map_on count count_congr indicator
  total total_cons total_map total_countingPair total_congr_on total_mono total_one total_const)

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

theorem vertex_mem (v : Vertex m) : v ∈ vertices m := by
  cases v with
  | centre => exact .head _
  | a i => exact .tail _ (List.mem_map.mpr ⟨(i,.first),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)
  | b i => exact .tail _ (List.mem_map.mpr ⟨(i,.second),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)
  | c i => exact .tail _ (List.mem_map.mpr ⟨(i,.third),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)
  | leaf i => exact .tail _ (List.mem_map.mpr ⟨(i,.last),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)

theorem vertices_nodup (m : Nat) : (vertices m).Nodup := by
  rw [vertices, List.nodup_cons]
  constructor
  · intro hm
    obtain ⟨⟨j,s⟩, _, he⟩ := List.mem_map.mp hm
    cases s <;> cases he
  · apply nodup_map_on _ (nodup_countingPair (nodup_indices m) Position.listing.nodup)
    intro ⟨i,p⟩ _ ⟨j,q⟩ _ he
    cases p <;> cases q <;> cases he <;> rfl

def VertexSet (m : Nat) := Vertex m → Prop

def IndependentSet (S : VertexSet m) : Prop := ∀ u v, S u → S v → ¬ Edge u v

noncomputable def vertexCard (S : VertexSet m) : Nat := count (vertices m) S

theorem rank_vertexCard (A : Config m) : vertexCard A.Has = A.rank := by
  have ho : indicator (A.Has .centre) = A.centre.toNat := by
    classical
    cases hc : A.centre <;> simp [Has, hc, Bool.toNat, indicator]
  unfold vertexCard count vertices Config.rank
  rw [total_cons, total_map, total_countingPair, ho]
  apply congrArg (fun x => A.centre.toNat + x)
  apply total_congr_on
  intro i _
  classical
  cases h : A.arm i <;> simp [Position.listing, armVertex, Has, h, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf, Arm.size, indicator]

noncomputable def encode (S : VertexSet m) : Config m := by
  classical exact ofSet S

theorem encode_has (S : VertexSet m) (hS : IndependentSet S) (v : Vertex m) :
    (encode S).Has v ↔ S v := by
  classical exact has_ofSet S hS v

theorem encode_independent (S : VertexSet m) (hS : IndependentSet S) : (encode S).Independent :=
  (independent_iff_edge _).mpr (fun u v hu hv =>
    hS u v ((encode_has S hS u).mp hu) ((encode_has S hS v).mp hv))

theorem encode_rank (S : VertexSet m) (hS : IndependentSet S) : (encode S).rank = vertexCard S := by
  rw [← rank_vertexCard]
  exact count_congr (fun v _ => encode_has S hS v)

theorem has_injective {A B : Config m} (h : ∀ v, A.Has v ↔ B.Has v) : A = B := by
  have hc := h .centre
  change (A.centre = true ↔ B.centre = true) at hc
  have hcentre : A.centre = B.centre := by
    cases ha : A.centre <;> cases hb : B.centre <;> simp [ha, hb] at hc ⊢
  apply eq_of_centre_arm hcentre
  intro i
  have ha := h (.a i)
  have hb := h (.b i)
  have hc := h (.c i)
  have hl := h (.leaf i)
  cases hA : A.arm i <;> cases hB : B.arm i <;>
    simp [Has, hA, hB, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at ha hb hc hl ⊢

noncomputable def vertexStar (r : Nat) (v : Vertex m) : List (VertexSet m) :=
  (star r v).map Has

theorem vertexStar_nodup (r : Nat) (v : Vertex m) : (vertexStar r v).Nodup :=
  nodup_map_on _ (star_nodup r v) (fun _ _ _ _ h => has_injective (fun i =>
    Iff.of_eq (congrArg (fun f => f i) h)))

theorem vertexStar_mem (r : Nat) (v : Vertex m) (S : VertexSet m) :
    S ∈ vertexStar r v ↔ IndependentSet S ∧ vertexCard S = r ∧ S v := by
  constructor
  · intro h
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, hr, hv⟩ := star_mem.mp hA
    exact ⟨(independent_iff_edge _).mp hi, (rank_vertexCard A).trans hr, hv⟩
  · rintro ⟨hS, hcard, hv⟩
    have hmem : encode S ∈ star r v := star_mem.mpr
      ⟨encode_independent S hS, (encode_rank S hS).trans hcard, (encode_has S hS v).mpr hv⟩
    exact List.mem_map.mpr ⟨encode S, hmem, funext (fun u => propext (encode_has S hS u))⟩

/-- The graph statement, formulated with actual subsets of the declared vertex set. -/
theorem graph_holroydTalbot {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (F : List (VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    F.length ≤ (vertexStar r (.leaf j)).length := by
  let G := F.map encode
  have hG : G.Nodup := nodup_map_on encode hF (fun A hA B hB he => funext (fun v => propext <|
    (encode_has A (hind A hA).1 v).symm.trans ((he ▸ encode_has B (hind B hB).1 v))))
  have hbase := holroydTalbot hm hr hbound G hG (by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hA
    exact ⟨encode_independent S (hind S hS).1, (encode_rank S (hind S hS).1).trans (hind S hS).2⟩) (by
    intro A hA B hB he
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hA
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hB
    obtain ⟨v, hSv, hTv⟩ := hinter S hS T hT (fun h => he (congrArg encode h))
    exact ⟨v, (encode_has S (hind S hS).1 v).mpr hSv, (encode_has T (hind T hT).1 v).mpr hTv⟩) j
  simpa only [G, List.length_map, vertexStar] using hbase

/-- Rank one is included, with no restriction other than having a leaf. -/
theorem graph_holroydTalbot_rank_one {m : Nat} (j : Fin m)
    (F : List (VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = 1)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) :
    F.length ≤ (vertexStar 1 (.leaf j)).length :=
  graph_holroydTalbot (by have := j.isLt; omega) (by decide)
    (by have := j.isLt; omega) F hF hind hinter j

theorem graph_leaf_star_maximum {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (v : Vertex m) (j : Fin m) :
    (vertexStar r v).length ≤ (vertexStar r (.leaf j)).length := by
  apply graph_holroydTalbot hm hr hbound _ (vertexStar_nodup r v)
  · intro A hA
    exact ⟨(vertexStar_mem r v A |>.mp hA).1, (vertexStar_mem r v A |>.mp hA).2.1⟩
  · intro A hA B hB _
    exact ⟨v, (vertexStar_mem r v A |>.mp hA).2.2, (vertexStar_mem r v B |>.mp hB).2.2⟩

theorem graph_leaf_star_attains (m r : Nat) (j : Fin m) :
    (vertexStar r (.leaf j)).Nodup ∧
    (∀ A ∈ vertexStar r (.leaf j), IndependentSet A ∧ vertexCard A = r) ∧
    (∀ A ∈ vertexStar r (.leaf j), ∀ B ∈ vertexStar r (.leaf j), ∃ v, A v ∧ B v) := by
  have h := fun A => (vertexStar_mem r (.leaf j) A).mp
  exact ⟨vertexStar_nodup r (.leaf j), fun A hA => ⟨(h A hA).1,(h A hA).2.1⟩,
    fun A hA B hB => ⟨.leaf j,(h A hA).2.2,(h B hB).2.2⟩⟩

theorem graph_star_exact (m r : Nat) (j : Fin m) :
    (vertexStar r (.leaf j)).length =
      total ((PairSeat.Config.listing m).items)
        (fun P => indicator (P.Has (.leaf j)) *
          ((completion r true P).length + (completion r false P).length)) := by
  simpa only [vertexStar, List.length_map] using star_exact m r j

def MaximalIndependent (A : Config m) : Prop :=
  A.Independent ∧ ∀ v, ¬ A.Has v → ∃ u, A.Has u ∧ Edge u v

private theorem maximal_arm_nonempty {A : Config m} (h : MaximalIndependent A) (i : Fin m) :
    A.arm i ≠ .empty := by
  intro he
  obtain ⟨u, hu, huv⟩ := h.2 (.leaf i) (by simp [Has, he, Arm.hasLeaf])
  cases u <;> simp only [Edge] at huv
  subst_vars
  simp [Has, he, Arm.hasC] at hu

private theorem maximal_arm_two {A : Config m} (h : MaximalIndependent A)
    (hroot : A.centre = false) (i : Fin m) : 2 ≤ (A.arm i).size := by
  have noSmall (v : Vertex m) (hv : ¬ A.Has v)
      (hd : ∀ u, Edge u v → ¬ A.Has u) : False := by
    obtain ⟨u,hu,he⟩ := h.2 v hv
    exact hd u he hu
  cases hcase : A.arm i
  · exact False.elim (maximal_arm_nonempty h i hcase)
  · apply False.elim
    apply noSmall (.c i) (by simp [Has, hcase, Arm.hasC])
    intro u he
    cases u <;> simp only [Edge] at he
    all_goals subst_vars; simp [Has,hcase,Arm.hasB,Arm.hasLeaf]
  · apply False.elim
    apply noSmall (.leaf i) (by simp [Has, hcase, Arm.hasLeaf])
    intro u he
    cases u <;> simp only [Edge] at he
    subst_vars
    simp [Has,hcase,Arm.hasC]
  · apply False.elim
    apply noSmall (.a i) (by simp [Has, hcase, Arm.hasA])
    intro u he
    cases u <;> simp only [Edge] at he
    · simp [Has,hroot]
    · subst_vars; simp [Has,hcase,Arm.hasB]
  · apply False.elim
    apply noSmall (.a i) (by simp [Has, hcase, Arm.hasA])
    intro u he
    cases u <;> simp only [Edge] at he
    · simp [Has,hroot]
    · subst_vars; simp [Has,hcase,Arm.hasB]
  all_goals decide

theorem maximal_rank_lower {A : Config m} (hm : 1 ≤ m)
    (h : MaximalIndependent A) : m+1 ≤ A.rank := by
  by_cases hc : A.centre = true
  · have hall := total_mono (xs := indices m) (f := fun _ => 1)
      (g := fun i => (A.arm i).size) (fun i _ => by
        have hn := maximal_arm_nonempty h i
        cases he : A.arm i <;> simp [he,Arm.size] at hn ⊢)
    rw [total_one,length_indices] at hall
    simp only [rank,hc,Bool.toNat]
    change m+1 ≤ 1 + _
    omega
  · have hh := Bool.eq_false_iff.mpr hc
    have hall := total_mono (xs := indices m) (f := fun _ => 2)
      (g := fun i => (A.arm i).size) (fun i _ => maximal_arm_two h hh i)
    rw [total_const,length_indices] at hall
    simp only [rank,hh,Bool.toNat]
    omega

theorem minimum_maximal_independent_rank (m : Nat) (hm : 1 ≤ m) :
    (∀ A : Config m, MaximalIndependent A → m+1 ≤ A.rank) ∧
    ∃ A : Config m, MaximalIndependent A ∧ A.rank = m+1 := by
  refine ⟨fun _ h => maximal_rank_lower hm h, ⟨⟨true, fun _ => .c⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · intro _ _ h
    exact h
  · intro v hv
    cases v with
    | centre => exact False.elim (hv rfl)
    | a i => exact ⟨.centre, rfl, trivial⟩
    | b i => exact ⟨.c i, trivial, rfl⟩
    | c i => exact False.elim (hv trivial)
    | leaf i => exact ⟨.c i, trivial, rfl⟩
  · change 1 + total (indices m) (fun _ => 1) = m+1
    rw [total_one, length_indices]
    omega

/-- Graph-language maximality is equivalent to independent domination. -/
def GraphMaximalIndependent (A : VertexSet m) : Prop :=
  IndependentSet A ∧ ∀ v, ¬ A v → ∃ u, A u ∧ Edge u v

theorem graph_minimum_maximal_independent_rank (m : Nat) (hm : 1 ≤ m) :
    (∀ A : VertexSet m, GraphMaximalIndependent A → m+1 ≤ vertexCard A) ∧
    ∃ A : VertexSet m, GraphMaximalIndependent A ∧ vertexCard A = m+1 := by
  obtain ⟨hl, A, ha, hr⟩ := minimum_maximal_independent_rank m hm
  constructor
  · intro S h
    rw [← encode_rank S h.1]
    apply hl
    refine ⟨encode_independent S h.1, ?_⟩
    intro v hv
    obtain ⟨u,hu,he⟩ := h.2 v (fun hv' => hv ((encode_has S h.1 v).mpr hv'))
    exact ⟨u,(encode_has S h.1 u).mpr hu,he⟩
  · exact ⟨A.Has,⟨(independent_iff_edge A).mp ha.1,ha.2⟩,(rank_vertexCard A).trans hr⟩

end Spider

