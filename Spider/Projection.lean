import Spider.Compression

namespace Spider
open Config PairSeat

private def SeatContact (root : Bool) (x y : Arm) : Prop :=
  (if root then x.hasB ∧ y.hasB else x.hasA ∧ y.hasA) ∨ (x.hasLeaf ∧ y.hasLeaf)

private def ArmContact (x y : Arm) : Prop :=
  (x.hasA ∧ y.hasA) ∨ (x.hasB ∧ y.hasB) ∨
    (x.hasC ∧ y.hasC) ∨ (x.hasLeaf ∧ y.hasLeaf)

private theorem projected_meets_iff (root : Bool) (A B : Config m) :
    (projection root A).EndpointMeets (projection root B) ↔
      ∃ i, SeatContact root (A.arm i) (B.arm i) := by
  constructor
  · rintro ⟨v, hA, hB⟩
    cases v with
    | centre => exact False.elim hA
    | a i =>
      refine ⟨i, .inl ?_⟩
      change (projectArm root (A.arm i)).hasA at hA
      change (projectArm root (B.arm i)).hasA at hB
      have ha := (projectArm_hasA root (A.arm i)).mp hA
      have hb := (projectArm_hasA root (B.arm i)).mp hB
      cases root <;> exact ⟨ha, hb⟩
    | b i => exact False.elim hA
    | leaf i =>
      change (projectArm root (A.arm i)).hasLeaf at hA
      change (projectArm root (B.arm i)).hasLeaf at hB
      exact ⟨i, .inr ⟨(projectArm_hasLeaf root (A.arm i)).mp hA,
        (projectArm_hasLeaf root (B.arm i)).mp hB⟩⟩
  · rintro ⟨i, hs | ⟨ha, hb⟩⟩
    · refine ⟨.a i, ?_, ?_⟩
      · change (projectArm root (A.arm i)).hasA
        apply (projectArm_hasA root (A.arm i)).mpr
        cases root <;> exact hs.1
      · change (projectArm root (B.arm i)).hasA
        apply (projectArm_hasA root (B.arm i)).mpr
        cases root <;> exact hs.2
    · exact ⟨.leaf i, (projectArm_hasLeaf root (A.arm i)).mpr ha,
        (projectArm_hasLeaf root (B.arm i)).mpr hb⟩

private theorem meets_at_centre_or_arm {A B : Config m} (h : A.Meets B) :
    (A.centre = true ∧ B.centre = true) ∨ ∃ i, ArmContact (A.arm i) (B.arm i) := by
  obtain ⟨v, hA, hB⟩ := h
  cases v with
  | centre => exact .inl ⟨hA, hB⟩
  | a i => exact .inr ⟨i, .inl ⟨hA, hB⟩⟩
  | b i => exact .inr ⟨i, .inr (.inl ⟨hA, hB⟩)⟩
  | c i => exact .inr ⟨i, .inr (.inr (.inl ⟨hA, hB⟩))⟩
  | leaf i => exact .inr ⟨i, .inr (.inr (.inr ⟨hA, hB⟩))⟩

private theorem clear_arms {F : Family m} {A B : Config m} {root : Bool}
    (hA : A ∈ F) (hcA : A.centre = root)
    (he : ∀ i, ¬ SeatContact root (A.arm i) (B.arm i))
    (clear : ∀ C ∈ F, C.centre = root → ∀ i,
      ¬ SeatContact root (C.arm i) (B.arm i) →
      ∃ D ∈ F, D.centre = root ∧ (∀ j, j ≠ i → D.arm j = C.arm j) ∧
        ¬ SeatContact root (D.arm i) (B.arm i) ∧ ¬ ArmContact (D.arm i) (B.arm i))
    (xs : List (Fin m)) :
    ∃ C ∈ F, C.centre = root ∧
      (∀ i, ¬ SeatContact root (C.arm i) (B.arm i)) ∧
      (∀ i ∈ xs, ¬ ArmContact (C.arm i) (B.arm i)) := by
  induction xs with
  | nil => exact ⟨A, hA, hcA, he, fun _ hj => nomatch hj⟩
  | cons i xs ih =>
    obtain ⟨C, hC, hcC, hse, hother⟩ := ih
    obtain ⟨D, hD, hcD, hout, hsi, hai⟩ := clear C hC hcC i (hse i)
    refine ⟨D, hD, hcD, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        exact hsi
      · rw [hout j hj]
        exact hse j
    · intro j hj
      by_cases hji : j = i
      · subst j
        exact hai
      · rw [hout j hji]
        exact hother j ((List.mem_cons.mp hj).resolve_left hji)

private theorem rooted_arm_clear {F : Family m} (hg : Good F r) (hst : Stable F)
    {B : Config m} (hB : B ∈ F) (hcB : B.centre = true) (C : Config m)
    (hC : C ∈ F) (hcC : C.centre = true) (i : Fin m)
    (hseat : ¬ SeatContact true (C.arm i) (B.arm i)) :
    ∃ D ∈ F, D.centre = true ∧ (∀ j, j ≠ i → D.arm j = C.arm j) ∧
        ¬ SeatContact true (D.arm i) (B.arm i) ∧ ¬ ArmContact (D.arm i) (B.arm i) := by
  classical
  have haC := (hg.2.1 C hC).1 hcC i
  have haB := (hg.2.1 B hB).1 hcB i
  by_cases hh : (C.arm i).hasC ∧ (B.arm i).hasC
  · refine ⟨CMove i C, hst.1 i C hC hh.1, by simpa using hcC,
      fun j hj => CMove_other i j C hj, ?_⟩
    have eC : C.arm i = .c := by
      cases h : C.arm i <;> simp [h, Arm.hasA, Arm.hasC] at haC hh ⊢
    have eB : B.arm i = .c := by
      cases h : B.arm i <;> simp [h, Arm.hasA, Arm.hasC] at haB hh ⊢
    simp [CMove_self, eC, eB, Arm.cToLeaf, SeatContact, ArmContact,
      Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]
  · refine ⟨C, hC, hcC, fun _ _ => rfl, hseat, ?_⟩
    intro h
    rcases h with ha | hb | hc | hl
    · exact haC ha.1
    · exact hseat (.inl hb)
    · exact hh hc
    · exact hseat (.inr hl)

private theorem unrooted_arm_clear {F : Family m} (hst : StableUnrooted F)
    {B : Config m} (C : Config m)
    (hC : C ∈ F) (hcC : C.centre = false) (i : Fin m)
    (hseat : ¬ SeatContact false (C.arm i) (B.arm i)) :
    ∃ D ∈ F, D.centre = false ∧ (∀ j, j ≠ i → D.arm j = C.arm j) ∧
        ¬ SeatContact false (D.arm i) (B.arm i) ∧ ¬ ArmContact (D.arm i) (B.arm i) := by
  classical
  by_cases hh : (C.arm i).hasC ∧ (B.arm i).hasC
  · refine ⟨CMove i C, hst.2.1 i C hC hh.1, by simpa using hcC,
      fun j hj => CMove_other i j C hj, ?_⟩
    have hhC := hh.1
    have hhB := hh.2
    cases eC : C.arm i <;> simp [eC, Arm.hasC] at hhC
    all_goals cases eB : B.arm i <;> simp [eB, Arm.hasC] at hhB
    all_goals simp [eC, eB, CMove_self, Arm.cToLeaf, SeatContact, ArmContact,
      Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at hseat ⊢
  · by_cases hb : (C.arm i).hasB ∧ (B.arm i).hasB
    · refine ⟨BMove i C, hst.2.2 i C hC hb.1, by simpa using hcC,
        fun j hj => BMove_other i j C hj, ?_⟩
      have hhC := hb.1
      have hhB := hb.2
      cases eC : C.arm i <;> simp [eC, Arm.hasB] at hhC
      all_goals cases eB : B.arm i <;> simp [eB, Arm.hasB] at hhB
      all_goals simp [eC, eB, BMove_self, Arm.bToA, SeatContact, ArmContact,
        Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at hseat ⊢
    · exact ⟨C, hC, hcC, fun _ _ => rfl, hseat, fun h => by
        rcases h with ha | hb' | hc | hl
        · exact hseat (.inl ha)
        · exact hb hb'
        · exact hh hc
        · exact hseat (.inr hl)⟩

/-- Two rooted independent r-sets leave a common empty arm in the HT range. -/
theorem joint_empty_arm {A B : Config m} (hcA : A.centre = true) (hcB : B.centre = true)
    (hrA : A.rank = r) (hrB : B.rank = r) (hbound : 2*r ≤ m+1) :
    ∃ i, A.arm i = .empty ∧ B.arm i = .empty := by
  classical
  apply Classical.byContradiction
  intro hn
  have pos (x : Arm) (hx : x ≠ .empty) : 1 ≤ x.size := by
    cases x <;> simp_all [Arm.size]
  have h : total (indices m) (fun _ => 1) ≤
      total (indices m) (fun i => (A.arm i).size + (B.arm i).size) := by
    apply total_mono
    intro i _
    by_cases hA : A.arm i = .empty
    · have hB := pos (B.arm i) (fun e => hn ⟨i, hA, e⟩)
      omega
    · have hA' := pos (A.arm i) hA
      omega
  rw [total_one, length_indices, total_add] at h
  simp only [rank, hcA, hcB, Bool.toNat] at hrA hrB
  change 1 + total (indices m) (fun i => (A.arm i).size) = r at hrA
  change 1 + total (indices m) (fun i => (B.arm i).size) = r at hrB
  omega

/-- The projections onto the b/leaf pairs of rooted members are intersecting,
    including a member paired with itself. -/
theorem rooted_endpoint_intersection {F : Family m} (hg : Good F r) (hst : Stable F)
    (hbound : 2*r ≤ m+1) {A B : Config m} (hA : A ∈ F) (hB : B ∈ F)
    (hcA : A.centre = true) (hcB : B.centre = true) :
    (projection true A).EndpointMeets (projection true B) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hseat (i : Fin m) : ¬ SeatContact true (A.arm i) (B.arm i) :=
    fun h => hn ((projected_meets_iff true A B).mpr ⟨i, h⟩)
  obtain ⟨C, hC, hcC, _, hclear⟩ :=
    clear_arms hA hcA hseat (rooted_arm_clear hg hst hB hcB) (indices m)
  obtain ⟨j, hjC, hjB⟩ := joint_empty_arm hcC hcB
    (hg.2.1 C hC).2 (hg.2.1 B hB).2 hbound
  have hR := hst.2 j C hC ⟨hcC, .inl hjC⟩
  rcases meets_at_centre_or_arm (hg.2.2 _ hR B hB) with hc | ⟨i, hi⟩
  · simp [RootMove_centre] at hc
  · by_cases he : i = j
    · subst i
      simp [hjB, ArmContact, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at hi
    · exact hclear i (mem_indices i) (by simpa only [RootMove_other j i C he] using hi)

/-- After the unrooted compression, the projections onto the a/leaf pairs
    are intersecting, including a member paired with itself. -/
theorem unrooted_endpoint_intersection {F : Family m} (hg : Good F r) (hst : StableUnrooted F)
    {A B : Config m} (hA : A ∈ F) (hB : B ∈ F) :
    (projection false A).EndpointMeets (projection false B) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hseat (i : Fin m) : ¬ SeatContact false (A.arm i) (B.arm i) :=
    fun h => hn ((projected_meets_iff false A B).mpr ⟨i, h⟩)
  obtain ⟨C, hC, hcC, _, hclear⟩ :=
    clear_arms hA (hst.1 A hA) hseat (unrooted_arm_clear hst) (indices m)
  rcases meets_at_centre_or_arm (hg.2.2 C hC B hB) with hc | ⟨i, hi⟩
  · simp [hcC] at hc
  · exact hclear i (mem_indices i) hi

end Spider

