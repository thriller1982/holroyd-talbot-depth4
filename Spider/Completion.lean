import Spider.Model
import Paired.Layer

namespace Spider
open PairSeat

/-- All allowable lifts of one arm. The two endpoints are (b,leaf) in the rooted
case and (a,leaf) in the unrooted case. -/
def available : Bool → PairSeat.Arm → List Arm
  | false, .empty => [.empty, .b, .c]
  | false, .a => [.a, .ac]
  | false, .leaf => [.leaf, .bl]
  | false, .ends => [.al]
  | true, .empty => [.empty, .c]
  | true, .a => [.b]
  | true, .leaf => [.leaf]
  | true, .ends => [.bl]
  | _, .b => []

theorem available_mem (root : Bool) (x : PairSeat.Arm) (s : Arm) :
    s ∈ available root x ↔ (root = true → ¬ s.hasA) ∧ projectArm root s = x := by
  cases root <;> cases x <;> cases s <;>
    simp [available, projectArm, Arm.hasA, Arm.hasB, Arm.hasLeaf]

theorem available_nodup (root : Bool) (x : PairSeat.Arm) : (available root x).Nodup := by
  cases root <;> cases x <;> decide

def choices (root : Bool) : (n : Nat) → (Fin n → PairSeat.Arm) → List (Fin n → Arm)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, p =>
    (CountingPair (available root (p 0)) (choices root n (fun i => p i.succ))).map
      (fun af => Fin.cases af.1 af.2)

theorem choices_mem (root : Bool) (p : Fin n → PairSeat.Arm) (f : Fin n → Arm) :
    f ∈ choices root n p ↔ ∀ i, f i ∈ available root (p i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      have hf : (fun i : Fin 0 => Fin.elim0 i) = f := funext (fun i => Fin.elim0 i)
      rw [← hf]
      exact .head _
  | succ n ih =>
    rw [choices]
    constructor
    · intro h
      obtain ⟨⟨u,g⟩, hmem, rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hg⟩ := mem_countingPair.mp hmem
      refine Fin.cases ?_ (fun i => ?_)
      · simpa using ha
      · simpa using (ih _ _).mp hg i
    · intro h
      refine List.mem_map.mpr ⟨(f 0, fun i => f i.succ), ?_, ?_⟩
      · exact mem_countingPair.mpr ⟨h 0, (ih _ _).mpr (fun i => h i.succ)⟩
      · exact funext (Fin.cases (by simp) (fun _ => by simp))

theorem choices_nodup (root : Bool) (p : Fin n → PairSeat.Arm) : (choices root n p).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices]
    apply nodup_map_on _ (nodup_countingPair (available_nodup _ _) (ih _))
    intro ⟨u,f⟩ _ ⟨v,g⟩ _ h
    apply Prod.ext
    · simpa using congrArg (fun (u : Fin (n+1) → Arm) => u 0) h
    · funext i
      simpa using congrArg (fun (u : Fin (n+1) → Arm) => u i.succ) h

def armRank (f : Fin n → Arm) : Nat := total (indices n) (fun i => (f i).size)

theorem armRank_cons (u : Arm) (f : Fin n → Arm) :
    armRank (Fin.cases u f) = u.size + armRank f := by
  simp [armRank, indices, total_map]

/-- Every independent lift of a fixed projection having the prescribed centre and rank. -/
noncomputable def completion (r : Nat) (root : Bool) (P : PairSeat.Config m) :
    List (Config m) :=
  if P.centre = false then
    (select (choices root m P.arm) (fun f => root.toNat + armRank f = r)).map
      (fun f => ⟨root,f⟩)
  else []

theorem completion_mem {r : Nat} {root : Bool} {P : PairSeat.Config m} {A : Config m} :
    A ∈ completion r root P ↔ A.centre = root ∧ A.Independent ∧ A.rank = r ∧
      projection root A = P := by
  by_cases hp : P.centre = false
  · rw [completion, if_pos hp]
    constructor
    · intro h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hr⟩ := mem_select.mp hf
      have ha := fun i => (available_mem root (P.arm i) (f i)).mp ((choices_mem _ _ _).mp hm i)
      refine ⟨rfl, fun hc i => (ha i).1 hc, hr, ?_⟩
      exact PairSeat.Config.eq_of_centre_arm hp.symm (fun i => (ha i).2)
    · rintro ⟨hroot, hind, hr, hP⟩
      apply List.mem_map.mpr
      refine ⟨A.arm, mem_select.mpr ⟨?_, ?_⟩, ?_⟩
      · apply (choices_mem _ _ _).mpr
        intro i
        exact (available_mem _ _ _).mpr
          ⟨fun h => hind (hroot.trans h) i, congrArg (fun C : PairSeat.Config m => C.arm i) hP⟩
      · simpa only [armRank, Config.rank, hroot] using hr
      · exact Config.eq_of_centre_arm hroot.symm (fun _ => rfl)
  · rw [completion, if_neg hp]
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, h⟩
      exact False.elim (hp ((congrArg PairSeat.Config.centre h).symm))

theorem completion_nodup (r : Nat) (root : Bool) (P : PairSeat.Config m) :
    (completion r root P).Nodup := by
  unfold completion
  split
  · exact nodup_map_on _ (nodup_select (choices_nodup _ _) _)
      (fun _ _ _ _ he => congrArg Config.arm he)
  · exact List.nodup_nil

/-- Coefficient of x^z in the product of factors 1+w*x. Signed degree
automatically gives zero when the desired rank is below the projection size. -/
def coefficient : List Nat → Int → Nat
  | [], z => if z = 0 then 1 else 0
  | w :: ws, z => coefficient ws z + w * coefficient ws (z - 1)

@[simp] theorem coefficient_zero_factor (ws : List Nat) (z : Int) :
    coefficient (0 :: ws) z = coefficient ws z := by simp [coefficient]

theorem coefficient_swap (u v : Nat) (ws : List Nat) (z : Int) :
    coefficient (u :: v :: ws) z = coefficient (v :: u :: ws) z := by
  simp only [coefficient, Nat.mul_add, Nat.mul_assoc]
  rw [← Nat.mul_assoc u v, Nat.mul_comm u v, Nat.mul_assoc v u]
  omega

theorem coefficient_move (ws ts : List Nat) (w : Nat) (z : Int) :
    coefficient (ws ++ w :: ts) z = coefficient (w :: ws ++ ts) z := by
  induction ws generalizing z with
  | nil => rfl
  | cons u ws ih =>
    simp only [List.cons_append]
    calc
      coefficient (u :: ws ++ w :: ts) z =
          coefficient (u :: w :: ws ++ ts) z := by
            change coefficient (ws ++ w :: ts) z + u * coefficient (ws ++ w :: ts) (z-1) =
              coefficient (w :: ws ++ ts) z + u * coefficient (w :: ws ++ ts) (z-1)
            rw [ih z, ih (z-1)]
      _ = coefficient (w :: u :: ws ++ ts) z := coefficient_swap _ _ _ _

def armFactor : Bool → PairSeat.Arm → Nat
  | false, .empty => 2
  | true, .empty => 1
  | false, .a | false, .leaf => 1
  | _, _ => 0

def armWeights (root : Bool) (p : Fin n → PairSeat.Arm) : List Nat :=
  (indices n).map (fun i => armFactor root (p i))

def endpointRank (p : Fin n → PairSeat.Arm) : Nat :=
  total (indices n) (fun i => (p i).endSize)

theorem available_count (root : Bool) (x : PairSeat.Arm) (hx : x ≠ .b)
    (f : Int → Nat) (z : Int) :
    total (available root x) (fun u => f (z - (u.size : Int))) =
      f (z - (x.endSize : Int)) + armFactor root x * f (z - (x.endSize : Int) - 1) := by
  have he : z - 1 - 1 = z - 2 := by omega
  cases root <;> cases x <;>
    simp [available, Arm.size, armFactor, PairSeat.Arm.endSize, he, Nat.two_mul] at hx ⊢
  all_goals omega

theorem choices_count (root : Bool) {n : Nat} (p : Fin n → PairSeat.Arm)
    (hp : ∀ i, p i ≠ .b) (z : Int) :
    count (choices root n p) (fun f => (armRank f : Int) = z) =
      coefficient (armWeights root p) (z - (endpointRank p : Int)) := by
  induction n generalizing z with
  | zero =>
    classical
    by_cases hz : 0 = z
    · subst z
      simp [choices, count, armRank, indices, indicator, coefficient, armWeights, endpointRank]
    · simp [choices, count, armRank, indices, indicator, hz, Ne.symm hz, coefficient,
        armWeights, endpointRank]
  | succ n ih =>
    let q : Fin n → PairSeat.Arm := fun i => p i.succ
    have hsplit :
        count (choices root (n+1) p) (fun f => (armRank f : Int) = z) =
        total (available root (p 0)) (fun u =>
          count (choices root n q) (fun f => (armRank f : Int) = z - (u.size : Int))) := by
      unfold count
      rw [choices, total_map, total_countingPair]
      apply total_congr_on
      intro u _
      apply total_congr_on
      intro f _
      apply indicator_congr
      change ((armRank (Fin.cases u f) : Int) = z) ↔ ((armRank f : Int) = z - (u.size : Int))
      rw [armRank_cons]
      omega
    rw [hsplit]
    have hstep :
        total (available root (p 0)) (fun u =>
          count (choices root n q) (fun f => (armRank f : Int) = z - (u.size : Int))) =
        total (available root (p 0)) (fun u =>
          coefficient (armWeights root q) ((z - (endpointRank q : Int)) - (u.size : Int))) := by
      apply total_congr_on
      intro u _
      rw [ih q (fun i => hp i.succ)]
      congr 1
      omega
    rw [hstep, available_count root (p 0) (hp 0)]
    have hrank : endpointRank p = (p 0).endSize + endpointRank q := by
      simp only [endpointRank, indices, total_cons, total_map, q] <;> rfl
    have hweight : armWeights root p = armFactor root (p 0) :: armWeights root q := by
      simp only [armWeights, indices, List.map_cons, List.map_map, q, Function.comp_def] <;> rfl
    rw [hrank, hweight]
    simp only [coefficient, Int.natCast_add]
    have hz : z - (endpointRank q : Int) - ((p 0).endSize : Int) =
        z - (((p 0).endSize : Int) + (endpointRank q : Int)) := by omega
    rw [hz]

def groupedWeights (root : Bool) (e s : Nat) : List Nat :=
  if root then List.replicate e 1
  else List.replicate e 2 ++ List.replicate s 1

theorem groupedWeights_empty (root : Bool) (e s : Nat) (z : Int) :
    coefficient (armFactor root .empty :: groupedWeights root e s) z =
      coefficient (groupedWeights root (e+1) s) z := by
  cases root <;> simp [groupedWeights, armFactor, List.replicate_succ]

theorem groupedWeights_single (root : Bool) (e s : Nat) (z : Int) :
    coefficient (armFactor root .a :: groupedWeights root e s) z =
      coefficient (groupedWeights root e (s+1)) z := by
  cases root
  · simpa [groupedWeights, armFactor, List.replicate_succ] using
      (coefficient_move (List.replicate e 2) (List.replicate s 1) 1 z).symm
  · simp [groupedWeights, armFactor]

theorem coefficient_grouped (root : Bool) (xs : List PairSeat.Arm) (z : Int) :
    coefficient (xs.map (armFactor root)) z =
      coefficient (groupedWeights root (count xs (fun x => x.shape = .empty))
        (count xs (fun x => x.shape = .single))) z := by
  classical
  induction xs generalizing z with
  | nil => cases root <;> rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    have he (z : Int) : coefficient (armFactor root x :: xs.map (armFactor root)) z =
        coefficient (armFactor root x :: groupedWeights root (count xs (fun y => y.shape = .empty))
          (count xs (fun y => y.shape = .single))) z := by
      simp only [coefficient, ih]
    rw [he]
    change _ = coefficient (groupedWeights root
      (indicator (x.shape = .empty) + count xs (fun y => y.shape = .empty))
      (indicator (x.shape = .single) + count xs (fun y => y.shape = .single))) z
    cases x with
    | empty =>
      simpa [PairSeat.Arm.shape, indicator, Nat.add_comm] using
        (groupedWeights_empty root (count xs (fun y => y.shape = .empty))
          (count xs (fun y => y.shape = .single)) z)
    | a =>
      simpa [PairSeat.Arm.shape, indicator, Nat.add_comm] using
        (groupedWeights_single root (count xs (fun y => y.shape = .empty))
          (count xs (fun y => y.shape = .single)) z)
    | b => simp [PairSeat.Arm.shape, armFactor, indicator]
    | leaf =>
      have hf : armFactor root .leaf = armFactor root .a := by cases root <;> rfl
      simpa [hf, PairSeat.Arm.shape, indicator, Nat.add_comm] using
        (groupedWeights_single root (count xs (fun y => y.shape = .empty))
          (count xs (fun y => y.shape = .single)) z)
    | ends => simp [PairSeat.Arm.shape, armFactor, indicator]

theorem no_middle_of_profile (P : PairSeat.Config m) (hb : PairSeat.Profile P .middle = 0)
    (i : Fin m) : P.arm i ≠ .b := by
  intro hi
  have hv : count (indices m) (fun j => j = i) ≤ PairSeat.Profile P .middle := by
    unfold PairSeat.Profile count
    apply total_mono
    intro j _
    classical
    by_cases h : j = i
    · subst j; simp [hi, PairSeat.Arm.shape, indicator]
    · simp [h, indicator]
  rw [count_once (nodup_indices m) (mem_indices i), hb] at hv
  omega

/-- Exact fibre count; for root=true the coefficient is from (1+x)^(m-d-s),
and for root=false from (1+2x)^(m-d-s)(1+x)^s. -/
theorem completion_count (r : Nat) (root : Bool) (P : PairSeat.Config m)
    (hc : P.centre = false) (hb : PairSeat.Profile P .middle = 0) :
    (completion r root P).length =
      coefficient (groupedWeights root (m - PairSeat.Profile P .double - PairSeat.Profile P .single)
        (PairSeat.Profile P .single))
        ((r : Int) - (root.toNat : Int) -
          ((PairSeat.Profile P .single + PairSeat.Profile P .double * 2 : Nat) : Int)) := by
  have hL : (completion r root P).length =
      count (choices root m P.arm) (fun f => (armRank f : Int) = (r : Int) - (root.toNat : Int)) := by
    rw [completion, if_pos hc, List.length_map, ← count_length]
    apply count_congr
    intro f _
    omega
  rw [hL, choices_count root P.arm (no_middle_of_profile P hb)]
  have hre : endpointRank P.arm = PairSeat.Profile P .single + PairSeat.Profile P .double * 2 :=
    PairSeat.endsize_profile P
  rw [hre]
  have hmap : armWeights root P.arm = ((indices m).map P.arm).map (armFactor root) := by
    simp [armWeights, List.map_map, Function.comp_def]
  rw [hmap, coefficient_grouped]
  have hshape (s : PairSeat.Shape) :
      count ((indices m).map P.arm) (fun x => x.shape = s) = PairSeat.Profile P s := by
    unfold PairSeat.Profile count
    exact total_map _ _ _
  rw [hshape, hshape]
  have h0 := PairSeat.profile_sum P
  rw [hb] at h0
  have he : PairSeat.Profile P .empty = m - PairSeat.Profile P .double - PairSeat.Profile P .single := by
    omega
  rw [he]

theorem completion_uniform (r : Nat) (root : Bool) {P Q : PairSeat.Config m}
    (h : PairSeat.layer P = PairSeat.layer Q) (hc : P.centre = false)
    (hb : PairSeat.Profile P .middle = 0) :
    (completion r root P).length = (completion r root Q).length := by
  have hd := PairSeat.layer_data h
  rw [completion_count r root P hc hb,
    completion_count r root Q (hd.1.symm.trans hc) ((hd.2 .middle).symm.trans hb),
    hd.2 .double, hd.2 .single]

/-- The selected leaf is already part of the projected data. -/
theorem completion_leaf_iff {r : Nat} {root : Bool} {P : PairSeat.Config m} {A : Config m}
    (hA : A ∈ completion r root P) (j : Fin m) :
    A.Has (.leaf j) ↔ P.Has (.leaf j) := by
  rw [← (completion_mem.mp hA).2.2.2]
  exact (projectArm_hasLeaf root (A.arm j)).symm

/-- Formula (4): coefficient of (1+x)^(m-d-s) for the centre-containing part. -/
theorem rooted_completion_count (r : Nat) (P : PairSeat.Config m)
    (hc : P.centre = false) (hb : PairSeat.Profile P .middle = 0) :
    (completion r true P).length =
      coefficient (List.replicate
        (m - PairSeat.Profile P .double - PairSeat.Profile P .single) 1)
        ((r : Int) - 1 - ((PairSeat.Profile P .single + PairSeat.Profile P .double * 2 : Nat) : Int)) := by
  simpa [groupedWeights, Bool.toNat] using completion_count r true P hc hb

/-- Formula (5): coefficient of (1+2x)^(m-d-s)(1+x)^s for the centre-free part. -/
theorem unrooted_completion_count (r : Nat) (P : PairSeat.Config m)
    (hc : P.centre = false) (hb : PairSeat.Profile P .middle = 0) :
    (completion r false P).length =
      coefficient (List.replicate
        (m - PairSeat.Profile P .double - PairSeat.Profile P .single) 2 ++
        List.replicate (PairSeat.Profile P .single) 1)
        ((r : Int) - ((PairSeat.Profile P .single + PairSeat.Profile P .double * 2 : Nat) : Int)) := by
  simpa [groupedWeights, Bool.toNat] using completion_count r false P hc hb

end Spider
