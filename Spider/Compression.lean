import Spider.Model

namespace Spider
open Config PairSeat

theorem meets_symm {A B : Config m} (h : A.Meets B) : B.Meets A := by
  obtain ⟨v, hA, hB⟩ := h
  exact ⟨v, hB, hA⟩

def Arm.cToLeaf : Arm → Arm
  | .c => .leaf
  | .ac => .al
  | s => s

def Arm.bToA : Arm → Arm
  | .b => .a
  | .bl => .al
  | s => s

def Arm.rootToLeaf : Arm → Arm
  | .empty => .leaf
  | .b => .bl
  | .c => .al
  | s => s

def CMove (i : Fin m) (A : Config m) : Config m := A.update i (A.arm i).cToLeaf
def BMove (i : Fin m) (A : Config m) : Config m := A.update i (A.arm i).bToA
def RootMove (i : Fin m) (A : Config m) : Config m :=
  ⟨false, (A.update i (A.arm i).rootToLeaf).arm⟩

def CEligible (i : Fin m) (A : Config m) : Prop := (A.arm i).hasC
def BEligible (i : Fin m) (A : Config m) : Prop := (A.arm i).hasB
def RootEligible (i : Fin m) (A : Config m) : Prop :=
  A.centre = true ∧ (A.arm i = .empty ∨ A.arm i = .b ∨ A.arm i = .c)

@[simp] theorem CMove_centre (i : Fin m) (A : Config m) :
    (CMove i A).centre = A.centre := rfl
@[simp] theorem BMove_centre (i : Fin m) (A : Config m) :
    (BMove i A).centre = A.centre := rfl
@[simp] theorem RootMove_centre (i : Fin m) (A : Config m) :
    (RootMove i A).centre = false := rfl

@[simp] theorem CMove_self (i : Fin m) (A : Config m) :
    (CMove i A).arm i = (A.arm i).cToLeaf := by simp [CMove]
@[simp] theorem BMove_self (i : Fin m) (A : Config m) :
    (BMove i A).arm i = (A.arm i).bToA := by simp [BMove]
@[simp] theorem RootMove_self (i : Fin m) (A : Config m) :
    (RootMove i A).arm i = (A.arm i).rootToLeaf := by simp [RootMove]

@[simp] theorem CMove_other (i j : Fin m) (A : Config m) (h : j ≠ i) :
    (CMove i A).arm j = A.arm j := by simp [CMove, h]
@[simp] theorem BMove_other (i j : Fin m) (A : Config m) (h : j ≠ i) :
    (BMove i A).arm j = A.arm j := by simp [BMove, h]
@[simp] theorem RootMove_other (i j : Fin m) (A : Config m) (h : j ≠ i) :
    (RootMove i A).arm j = A.arm j := by simp [RootMove, h]

theorem CMove_inj {i : Fin m} {A B : Config m} (ha : CEligible i A)
    (hb : CEligible i B) (he : CMove i A = CMove i B) : A = B := by
  have hc := congrArg Config.centre he
  refine eq_of_centre_arm hc fun j => ?_
  have h := congrArg (fun C => C.arm j) he
  by_cases hj : j = i
  · subst j
    cases hA : A.arm i <;> cases hB : B.arm i <;>
      simp [CEligible, hA, hB, Arm.hasC, Arm.cToLeaf] at ha hb h ⊢
  · simpa [hj] using h

theorem BMove_inj {i : Fin m} {A B : Config m} (ha : BEligible i A)
    (hb : BEligible i B) (he : BMove i A = BMove i B) : A = B := by
  have hc := congrArg Config.centre he
  refine eq_of_centre_arm hc fun j => ?_
  have h := congrArg (fun C => C.arm j) he
  by_cases hj : j = i
  · subst j
    cases hA : A.arm i <;> cases hB : B.arm i <;>
      simp [BEligible, hA, hB, Arm.hasB, Arm.bToA] at ha hb h ⊢
  · simpa [hj] using h

theorem RootMove_inj {i : Fin m} {A B : Config m} (ha : RootEligible i A)
    (hb : RootEligible i B) (he : RootMove i A = RootMove i B) : A = B := by
  refine eq_of_centre_arm (ha.1.trans hb.1.symm) fun j => ?_
  have h := congrArg (fun C => C.arm j) he
  by_cases hj : j = i
  · subst j
    rcases ha.2 with ha | ha | ha <;> rcases hb.2 with hb | hb | hb <;>
      simp [ha, hb, Arm.rootToLeaf] at h ⊢
  · simpa [hj] using h

theorem CMove_has {i : Fin m} {A : Config m} (ha : CEligible i A) (v : Vertex m) :
    (CMove i A).Has v ↔ v = .leaf i ∨ (v ≠ .c i ∧ A.Has v) := by
  cases v with
  | centre => simp [Has]
  | a j | b j | c j | leaf j =>
    by_cases hj : j = i
    · subst j
      cases hA : A.arm i <;>
        simp [CEligible, Has, hA, Arm.cToLeaf, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at ha ⊢
    · simp [Has, hj]

theorem BMove_has {i : Fin m} {A : Config m} (ha : BEligible i A) (v : Vertex m) :
    (BMove i A).Has v ↔ v = .a i ∨ (v ≠ .b i ∧ A.Has v) := by
  cases v with
  | centre => simp [Has]
  | a j | b j | c j | leaf j =>
    by_cases hj : j = i
    · subst j
      cases hA : A.arm i <;>
        simp [BEligible, Has, hA, Arm.bToA, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at ha ⊢
    · simp [Has, hj]

theorem CMove_fresh {i : Fin m} {A : Config m} (h : CEligible i A) : ¬ A.Has (.leaf i) := by
  cases hA : A.arm i <;> simp [CEligible, Has, hA, Arm.hasC, Arm.hasLeaf] at h ⊢

theorem BMove_fresh {i : Fin m} {A : Config m} (h : BEligible i A) : ¬ A.Has (.a i) := by
  cases hA : A.arm i <;> simp [BEligible, Has, hA, Arm.hasB, Arm.hasA] at h ⊢

theorem rootMove_leaf {i : Fin m} {A : Config m} (ha : RootEligible i A) :
    (RootMove i A).Has (.leaf i) := by
  rcases ha.2 with ha | ha | ha <;> simp [Has, ha, Arm.rootToLeaf, Arm.hasLeaf]

theorem RootMove_keep {i : Fin m} {A : Config m} (ha : RootEligible i A)
    {v : Vertex m} (hoc : v ≠ .centre) (hci : v ≠ .c i) (hv : A.Has v) :
    (RootMove i A).Has v := by
  cases v with
  | centre => exact False.elim (hoc rfl)
  | a j | b j | c j | leaf j =>
    by_cases hj : j = i
    · subst j
      rcases ha.2 with ha | ha | ha <;>
        simp [Has, ha, Arm.rootToLeaf, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at hci hv ⊢
    · simpa [Has, hj] using hv

theorem RootMove_source_witness {i : Fin m} {A B : Config m} (ha : RootEligible i A)
    (hb : RootEligible i B) {v : Vertex m} (hv : A.Has v) (hw : (RootMove i B).Has v) :
    (RootMove i A).Has v ∧ B.Has v := by
  cases v with
  | centre => simp [Has] at hw
  | a j | b j | c j | leaf j =>
    by_cases hj : j = i
    · subst j
      rcases ha.2 with ha | ha | ha <;> rcases hb.2 with hb | hb | hb <;>
        simp [Has, ha, hb, Arm.rootToLeaf, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf] at hv hw ⊢
    · exact ⟨by simpa [Has, hj] using hv, by simpa [Has, hj] using hw⟩

theorem rootEligible_hasLeaf_or_move {A : Config m} (ind : A.Independent)
    (hc : A.centre = true) (i : Fin m) : A.Has (.leaf i) ∨ RootEligible i A := by
  have ha := ind hc i
  cases h : A.arm i <;> simp [Has, RootEligible, hc, h, Arm.hasLeaf, Arm.hasA] at ha ⊢

theorem CMove_data {i : Fin m} {A : Config m} (ha : CEligible i A) (hi : A.Independent) :
    (CMove i A).Independent ∧ (CMove i A).rank = A.rank ∧
      (CMove i A).leaves = A.leaves + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc j
    by_cases h : j = i
    · subst j
      have hh := hi hc i
      cases hA : A.arm i <;> simp [CEligible, hA, Arm.hasC, Arm.cToLeaf, Arm.hasA] at ha hh ⊢
    · simpa [h] using hi hc j
  · have hh := A.update_rank i (A.arm i).cToLeaf
    change (CMove i A).rank + (A.arm i).size = A.rank + (A.arm i).cToLeaf.size at hh
    cases hA : A.arm i <;> simp [CEligible, hA, Arm.hasC, Arm.cToLeaf, Arm.size] at ha hh <;> omega
  · have hh := A.update_leaves i (A.arm i).cToLeaf
    change (CMove i A).leaves + (A.arm i).leafCount = A.leaves + (A.arm i).cToLeaf.leafCount at hh
    cases hA : A.arm i <;>
      simp [CEligible, hA, Arm.hasC, Arm.cToLeaf, Arm.leafCount] at ha hh <;> omega

theorem BMove_data {i : Fin m} {A : Config m} (ha : BEligible i A)
    (hc : A.centre = false) : (BMove i A).Independent ∧ (BMove i A).rank = A.rank := by
  refine ⟨by simp [Independent, hc], ?_⟩
  have hh := A.update_rank i (A.arm i).bToA
  change (BMove i A).rank + (A.arm i).size = A.rank + (A.arm i).bToA.size at hh
  cases hA : A.arm i <;> simp [BEligible, hA, Arm.hasB, Arm.bToA, Arm.size] at ha hh <;> omega

theorem RootMove_data {i : Fin m} {A : Config m} (ha : RootEligible i A) :
    (RootMove i A).Independent ∧ (RootMove i A).rank = A.rank ∧
      (RootMove i A).leaves = A.leaves + 1 := by
  refine ⟨by simp [Independent], ?_, ?_⟩
  · have hh := A.update_rank i (A.arm i).rootToLeaf
    have hr : (A.update i (A.arm i).rootToLeaf).rank =
        1 + (RootMove i A).rank := by simp [rank, RootMove, update, ha.1, Bool.toNat]
    rw [hr] at hh
    rcases ha.2 with he | he | he <;> simp [he, Arm.rootToLeaf, Arm.size] at hh <;> omega
  · have hh := A.update_leaves i (A.arm i).rootToLeaf
    rcases ha.2 with he | he | he <;> simpa [leaves, RootMove, he, Arm.rootToLeaf, Arm.leafCount] using hh

abbrev Family (m : Nat) := List (Config m)

def Good (F : Family m) (r : Nat) : Prop :=
  F.Nodup ∧ (∀ A ∈ F, A.Independent ∧ A.rank = r) ∧
  (∀ A ∈ F, ∀ B ∈ F, A.Meets B)

def Closed (F : Family m) (eligible : Config m → Prop) (move : Config m → Config m) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

noncomputable def moved (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) (A : Config m) : Config m := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

noncomputable def shrink (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) : Family m := F.map (moved F eligible move)

theorem shrink_good {F : Family m} {r : Nat} {eligible : Config m → Prop}
    {move : Config m → Config m} (hg : Good F r)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hboth : ∀ A ∈ F, ∀ B ∈ F, eligible A → eligible B → (move A).Meets (move B))
    (hone : ∀ A ∈ F, ∀ B ∈ F, eligible A → (eligible B → move B ∈ F) → (move A).Meets B) :
    Good (shrink F eligible move) r := by
  classical
  refine ⟨nodup_map_on _ hg.1 ?_, ?_, ?_⟩
  · intro A hA B hB he
    simp only [moved] at he
    split at he <;> rename_i ha <;> split at he <;> rename_i hb
    · exact hinj ha.1 hb.1 he
    · exact False.elim (ha.2 (he ▸ hB))
    · exact False.elim (hb.2 (he.symm ▸ hA))
    · exact he
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    unfold moved
    split
    · rename_i h
      have hh := hproperties A hA h.1
      exact ⟨hh.1, hh.2.trans (hg.2.1 A hA).2⟩
    · exact hg.2.1 A hA
  · intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    simp only [moved]
    split <;> rename_i ha <;> split <;> rename_i hb
    · exact hboth A hA B hB ha.1 hb.1
    · exact hone A hA B hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h, hn⟩)
    · exact meets_symm (hone B hB A hA hb.1 (fun h => Classical.byContradiction fun hn => ha ⟨h, hn⟩))
    · exact hg.2.2 A hA B hB

theorem shrink_length (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) : (shrink F eligible move).length = F.length := by
  simp [shrink]

theorem shrink_progress {F : Family m} {eligible : Config m → Prop}
    {move : Config m → Config m} (hn : ¬ Closed F eligible move)
    (w : Config m → Nat) (h : ∀ A ∈ F, eligible A → w A < w (move A)) :
    total F w < total (shrink F eligible move) w := by
  classical
  rw [shrink, total_map]
  apply total_lt
  · intro A hA
    unfold moved
    split
    · rename_i ht; exact Nat.le_of_lt (h A hA ht.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro he
      apply hn
      intro A hA hE
      exact Classical.byContradiction (fun h => he ⟨A, hA, hE, h⟩)
    obtain ⟨A, hA, he, hm⟩ := hh
    exact ⟨A, hA, by simpa [moved, he, hm] using h A hA he⟩


/-- The two ordinary arm compressions are instances of moving a single vertex. -/
theorem replacement_shrink_good {F : Family m} {r : Nat} {eligible : Config m → Prop}
    {move : Config m → Config m} (hg : Good F r) (src dst : Vertex m)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hsrc : ∀ A, eligible A ↔ A.Has src)
    (hfresh : ∀ A, eligible A → ¬ A.Has dst)
    (hmem : ∀ A, eligible A → ∀ v, (move A).Has v ↔ v = dst ∨ (v ≠ src ∧ A.Has v)) :
    Good (shrink F eligible move) r := by
  apply shrink_good hg hinj hproperties
  · intro A _ B _ ha hb
    exact ⟨dst, (hmem A ha dst).mpr (.inl rfl), (hmem B hb dst).mpr (.inl rfl)⟩
  · intro A hA B hB ha hstay
    by_cases hb : eligible B
    · obtain ⟨v, hAv, hmv⟩ := hg.2.2 A hA (move B) (hstay hb)
      rcases (hmem B hb v).mp hmv with he | hv
      · subst v; exact False.elim (hfresh A ha hAv)
      · exact ⟨v, (hmem A ha v).mpr (.inr ⟨hv.1, hAv⟩), hv.2⟩
    · obtain ⟨v, hAv, hBv⟩ := hg.2.2 A hA B hB
      exact ⟨v, (hmem A ha v).mpr (.inr ⟨fun h => hb ((hsrc B).mpr (h ▸ hBv)), hAv⟩), hBv⟩

theorem C_shrink_good {F : Family m} (hg : Good F r) (i : Fin m) :
    Good (shrink F (CEligible i) (CMove i)) r := by
  refine replacement_shrink_good hg (.c i) (.leaf i) (fun ha hb he => CMove_inj ha hb he)
    (fun A hA ha => ?_) (fun _ => Iff.rfl) (fun _ => CMove_fresh) (fun _ => CMove_has)
  have h := CMove_data ha (hg.2.1 A hA).1
  exact ⟨h.1, h.2.1⟩

theorem B_shrink_good {F : Family m} (hg : Good F r) (i : Fin m)
    (hc : ∀ A ∈ F, A.centre = false) :
    Good (shrink F (BEligible i) (BMove i)) r :=
  replacement_shrink_good hg (.b i) (.a i) (fun ha hb he => BMove_inj ha hb he)
    (fun A hA ha => BMove_data ha (hc A hA)) (fun _ => Iff.rfl) (fun _ => BMove_fresh)
    (fun _ => BMove_has)

theorem Root_shrink_good {F : Family m} (hg : Good F r)
    (stable : ∀ i, Closed F (CEligible i) (CMove i)) (i : Fin m) :
    Good (shrink F (RootEligible i) (RootMove i)) r := by
  apply shrink_good hg (fun ha hb he => RootMove_inj ha hb he)
  · intro A _ he
    exact ⟨(RootMove_data he).1, (RootMove_data he).2.1⟩
  · intro A _ B _ ha hb
    exact ⟨.leaf i, rootMove_leaf ha, rootMove_leaf hb⟩
  · intro A hA B hB ha hstay
    by_cases hc : B.centre = true
    · rcases rootEligible_hasLeaf_or_move (hg.2.1 B hB).1 hc i with hl | hb
      · exact ⟨.leaf i, rootMove_leaf ha, hl⟩
      · obtain ⟨v, hv, hw⟩ := hg.2.2 A hA _ (hstay hb)
        exact ⟨v, RootMove_source_witness ha hb hv hw⟩
    · obtain ⟨v, hAv, hBv⟩ := hg.2.2 A hA B hB
      by_cases hv : v = .c i
      · subst v
        have hbc : CEligible i B := hBv
        obtain ⟨v, hv, hw⟩ := hg.2.2 A hA _ (stable i B hB hbc)
        rcases (CMove_has hbc v).mp hw with h | h
        · subst v
          rcases ha.2 with he | he | he <;> simp [Has, he, Arm.hasLeaf] at hv
        · exact ⟨v, RootMove_keep ha (fun e => by subst v; exact hc h.2) h.1 hv, h.2⟩
      · exact ⟨v, RootMove_keep ha (fun e => by subst v; exact hc hBv) hv hAv, hBv⟩

theorem leaves_le_rank (A : Config m) : A.leaves ≤ A.rank := by
  have h : total (indices m) (fun i => (A.arm i).leafCount) ≤
      total (indices m) (fun i => (A.arm i).size) := by
    apply total_mono
    intro i _
    cases A.arm i <;> decide
  unfold leaves rank
  omega

/-- Bounded increasing integer weights imply existence of a final stable family. -/
private theorem normalize_weight
    (w : Config m → Nat) (hw : ∀ A, w A ≤ A.rank) (P stable : Family m → Prop)
    (step : ∀ F, Good F r → P F → stable F ∨
      ∃ G, Good G r ∧ P G ∧ G.length = F.length ∧ total F w < total G w)
    {F : Family m} (hg : Good F r) (hp : P F) :
    ∃ G : Family m, Good G r ∧ G.length = F.length ∧ P G ∧ stable G := by
  have bound (K : Family m) (hK : Good K r) : total K w ≤ K.length * r := by
    simpa only [total_const] using (total_mono (xs := K) (f := w) (g := fun _ => r)
      (fun A hA => (hK.2.1 A hA).2 ▸ hw A))
  suffices h : ∀ n (F : Family m), F.length * r - total F w = n →
      Good F r → P F → ∃ G : Family m, Good G r ∧ G.length = F.length ∧ P G ∧ stable G from
    h _ F rfl hg hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F he hg hp
    rcases step F hg hp with hs | ⟨G, hG, hGP, hlen, hi⟩
    · exact ⟨F, hg, rfl, hp, hs⟩
    · have hlt : G.length * r - total G w < n := by
        have hGbound := bound G hG
        have hFbound := bound F hg
        rw [hlen] at hGbound ⊢
        omega
      obtain ⟨K, hK, hkl, hkp, hks⟩ := ih _ hlt _ rfl hG hGP
      exact ⟨K, hK, hkl.trans hlen, hkp, hks⟩

def Stable (F : Family m) : Prop :=
  (∀ i, Closed F (CEligible i) (CMove i)) ∧
  (∀ i, Closed F (RootEligible i) (RootMove i))

theorem normalize {F : Family m} (hg : Good F r) :
    ∃ G : Family m, Good G r ∧ G.length = F.length ∧ Stable G := by
  classical
  have step (F : Family m) (hF : Good F r) (_ : True) : Stable F ∨
      ∃ G : Family m, Good G r ∧ True ∧ G.length = F.length ∧ total F Config.leaves < total G Config.leaves := by
    by_cases hc : ∀ i, Closed F (CEligible i) (CMove i)
    · by_cases hr : ∀ i, Closed F (RootEligible i) (RootMove i)
      · exact .inl ⟨hc, hr⟩
      · obtain ⟨i, hi⟩ := Classical.not_forall.mp hr
        exact .inr ⟨_, Root_shrink_good hF hc i, trivial, shrink_length _ _ _,
          shrink_progress hi _ (fun _ _ ha => by rw [(RootMove_data ha).2.2]; omega)⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hc
      exact .inr ⟨_, C_shrink_good hF i, trivial, shrink_length _ _ _,
        shrink_progress hi _ (fun A hA ha => by rw [(CMove_data ha (hF.2.1 A hA).1).2.2]; omega)⟩
  obtain ⟨G, hG, hl, _, hs⟩ := normalize_weight Config.leaves leaves_le_rank (fun _ => True) Stable step hg trivial
  exact ⟨G, hG, hl, hs⟩

def Arm.endCount : Arm → Nat
  | .a | .leaf | .ac | .bl => 1
  | .al => 2
  | _ => 0

def Config.endpoints (A : Config m) : Nat := total (indices m) (fun i => (A.arm i).endCount)

theorem endpoints_le_rank (A : Config m) : A.endpoints ≤ A.rank := by
  have h : total (indices m) (fun i => (A.arm i).endCount) ≤
      total (indices m) (fun i => (A.arm i).size) :=
    total_mono (fun i _ => by cases A.arm i <;> decide)
  unfold Config.endpoints rank
  omega

theorem endpoints_update (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).endpoints + (A.arm i).endCount = A.endpoints + s.endCount := by
  simpa only [Config.endpoints, update_at] using
    (total_replace (f := fun j => ((A.update i s).arm j).endCount)
      (g := fun j => (A.arm j).endCount) (nodup_indices m) (mem_indices i)
      (fun j hj => congrArg Arm.endCount (A.update_other i j s hj)))

theorem CMove_endpoints {A : Config m} {i : Fin m} (h : CEligible i A) :
    A.endpoints < (CMove i A).endpoints := by
  have he := endpoints_update A i (A.arm i).cToLeaf
  change (CMove i A).endpoints + (A.arm i).endCount = A.endpoints + (A.arm i).cToLeaf.endCount at he
  cases hA : A.arm i <;> simp [CEligible, hA, Arm.hasC, Arm.cToLeaf, Arm.endCount] at h he <;> omega

theorem BMove_endpoints {A : Config m} {i : Fin m} (h : BEligible i A) :
    A.endpoints < (BMove i A).endpoints := by
  have he := endpoints_update A i (A.arm i).bToA
  change (BMove i A).endpoints + (A.arm i).endCount = A.endpoints + (A.arm i).bToA.endCount at he
  cases hA : A.arm i <;> simp [BEligible, hA, Arm.hasB, Arm.bToA, Arm.endCount] at h he <;> omega

private theorem shrink_unrooted {F : Family m} {eligible : Config m → Prop}
    {move : Config m → Config m} (hc : ∀ A ∈ F, A.centre = false)
    (hm : ∀ A, (move A).centre = A.centre) :
    ∀ A ∈ shrink F eligible move, A.centre = false := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  unfold moved
  split
  · rw [hm]; exact hc B hB
  · exact hc B hB

def StableUnrooted (F : Family m) : Prop :=
  (∀ A ∈ F, A.centre = false) ∧
  (∀ i, Closed F (CEligible i) (CMove i)) ∧
  (∀ i, Closed F (BEligible i) (BMove i))

theorem normalizeUnrooted {F : Family m} (hg : Good F r) (hc : ∀ A ∈ F, A.centre = false) :
    ∃ G : Family m, Good G r ∧ G.length = F.length ∧ StableUnrooted G := by
  let P (F : Family m) := ∀ A ∈ F, A.centre = false
  let S (F : Family m) := (∀ i, Closed F (CEligible i) (CMove i)) ∧
    (∀ i, Closed F (BEligible i) (BMove i))
  have step (F : Family m) (hF : Good F r) (hP : P F) : S F ∨
      ∃ G, Good G r ∧ P G ∧ G.length = F.length ∧ total F Config.endpoints < total G Config.endpoints := by
    classical
    by_cases hc : ∀ i, Closed F (CEligible i) (CMove i)
    · by_cases hb : ∀ i, Closed F (BEligible i) (BMove i)
      · exact .inl ⟨hc, hb⟩
      · obtain ⟨i, hi⟩ := Classical.not_forall.mp hb
        exact .inr ⟨_, B_shrink_good hF i hP, shrink_unrooted hP (BMove_centre i),
          shrink_length _ _ _, shrink_progress hi _ (fun _ _ => BMove_endpoints)⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hc
      exact .inr ⟨_, C_shrink_good hF i, shrink_unrooted hP (CMove_centre i),
        shrink_length _ _ _, shrink_progress hi _ (fun _ _ => CMove_endpoints)⟩
  obtain ⟨G, hG, hl, hp, hs⟩ := normalize_weight Config.endpoints endpoints_le_rank P S step hg hc
  exact ⟨G, hG, hl, hp, hs⟩

end Spider

