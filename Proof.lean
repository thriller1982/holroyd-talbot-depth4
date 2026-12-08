module

public import Init

@[expose] public section

private theorem list_nil_of_length_zero {α : Type u} {xs : List α} (h : xs.length = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a xs => simp at h

/- Source module: Paired/Finite.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat

/-- A duplicate-free enumeration of the individual arms. -/
def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ

theorem mem_indices (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [indices]
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j, ih j, rfl⟩))

@[simp] theorem length_indices (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indices, ih]

theorem nodup_map_on (f : α → β) {xs : List α} (hd : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd.2 (fun x hx y hy => hi x (.tail a hx) y (.tail a hy))⟩
    intro hf
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hf
    have hab := hi b (.tail a hb) a (.head xs) he
    exact hd.1 (hab ▸ hb)

theorem nodup_indices (n : Nat) : (indices n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [indices, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, he⟩ := List.mem_map.mp h
      have hv := congrArg Fin.val he
      change j.val + 1 = 0 at hv
      omega
    · exact nodup_map_on Fin.succ ih (fun a _ b _ h => Fin.ext (by
        have hv := congrArg Fin.val h
        change a.val + 1 = b.val + 1 at hv
        omega))

def total (xs : List α) (weight : α → Nat) : Nat :=
  (xs.map weight).sum

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_map (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_mono {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h x (.head xs)) (ih fun y hy => h y (.tail x hy))

theorem total_lt {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) (hstrict : ∃ x ∈ xs, f x < g x) :
    total xs f < total xs g := by
  induction xs with
  | nil => obtain ⟨_, hx, _⟩ := hstrict; cases hx
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (.tail x hy)
    obtain ⟨y, hy, hs⟩ := hstrict
    simp only [total_cons]
    rcases List.mem_cons.mp hy with he | hy
    · subst y
      have := total_mono ht
      omega
    · have htail := ih ht ⟨y, hy, hs⟩
      have hhead := h x (.head xs)
      omega

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

@[simp] theorem total_one (xs : List α) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih, List.length_cons]; omega

theorem total_replace [DecidableEq α] {xs : List α} {i : α}
    (hn : xs.Nodup) (hi : i ∈ xs) {f g : α → Nat}
    (he : ∀ j, j ≠ i → f j = g j) :
    total xs f + g i = total xs g + f i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    simp only [total_cons]
    by_cases h : x = i
    · subst x
      have e : total xs f = total xs g := Nat.le_antisymm
        (total_mono fun j hj => Nat.le_of_eq (he j (fun h => hx (h ▸ hj))))
        (total_mono fun j hj => Nat.le_of_eq (he j (fun h => hx (h ▸ hj))).symm)
      omega
    · have hh := he x h
      have hmem := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      have ht := ih hxs hmem
      omega

theorem perm_of_mem_iff {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons a ys => cases (h a).mpr (.head ys)
  | cons a xs ih =>
    have hp := List.perm_cons_erase ((h a).mp (.head xs))
    apply (List.Perm.cons a (ih (List.nodup_cons.mp hx).2 (hy.erase a) ?_)).trans hp.symm
    intro b
    rw [hy.mem_erase_iff]
    constructor
    · intro hb
      exact ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb), (h b).mp (.tail a hb)⟩
    · rintro ⟨hne, hb⟩
      exact (List.mem_cons.mp ((h b).mpr hb)).resolve_left hne

theorem length_le_of_subset {xs ys : List α} (hx : xs.Nodup)
    (hs : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hm := hs a (.head xs)
    have hd := List.nodup_cons.mp hx
    have hl := ih hd.2 (ys := ys.erase a) (fun b hb => by
      have hne : b ≠ a := fun e => hd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hs b (.tail a hb)))
    have hy := (List.perm_cons_erase hm).length_eq
    simp only [List.length_cons] at hy ⊢
    omega

theorem total_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_const (xs : List α) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem total_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [total_cons, ih]
    exact (total_add ys (f x) (fun y => total xs (fun a => f a y))).symm

theorem total_congr_on {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_mono fun x hx => Nat.le_of_eq (h x hx))
    (total_mono fun x hx => Nat.le_of_eq (h x hx).symm)

theorem nodup_attach {xs : List α} (h : xs.Nodup) : xs.attach.Nodup := by
  have hm : (xs.attach.map Subtype.val).Nodup := by simpa using h
  exact List.Pairwise.of_map Subtype.val (fun a b he e => he (congrArg Subtype.val e)) hm

theorem exists_least_int (xs : List α) (h : xs ≠ []) (f : α → Int) :
    ∃ a ∈ xs, ∀ b ∈ xs, f a ≤ f b := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons a xs ih =>
    by_cases hn : xs = []
    · subst xs
      refine ⟨a, .head _, fun b hb => ?_⟩
      have he : b = a := by simpa using hb
      rw [he]
      exact Int.le_refl _
    · obtain ⟨c, hc, hmin⟩ := ih hn
      by_cases he : f a ≤ f c
      · exact ⟨a, .head _, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Int.le_refl _
          · exact Int.le_trans he (hmin b hb)⟩
      · exact ⟨c, .tail _ hc, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact hmin b hb⟩

end PairSeat

/- Source module: Paired/Counting.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat

noncomputable def indicator (p : Prop) : Nat := by
  classical exact if p then 1 else 0

noncomputable def select (xs : List α) (p : α → Prop) : List α := by
  classical exact xs.filter (fun x => decide (p x))

@[simp] theorem mem_select {xs : List α} {p : α → Prop} {x : α} :
    x ∈ select xs p ↔ x ∈ xs ∧ p x := by
  classical simp [select]

theorem nodup_select {xs : List α} (hd : xs.Nodup) (p : α → Prop) : (select xs p).Nodup := by
  classical
  unfold select
  exact List.filter_sublist.nodup hd

theorem select_cons (a : α) (xs : List α) (p : α → Prop) :
    select (a :: xs) p = @ite _ (p a) (Classical.propDecidable _) (a :: select xs p) (select xs p) := by
  classical
  by_cases h : p a <;> simp [select, h]

noncomputable def count (xs : List α) (p : α → Prop) : Nat := total xs (fun x => indicator (p x))

theorem count_length (xs : List α) (p : α → Prop) : count xs p = (select xs p).length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [select_cons]
    change indicator (p a) + count xs p = _
    rw [ih]
    by_cases h : p a <;> simp [indicator, h] <;> omega

theorem indicator_congr {p q : Prop} (h : p ↔ q) : indicator p = indicator q := by
  rw [propext h]

theorem count_congr {xs : List α} {p q : α → Prop} (h : ∀ x ∈ xs, p x ↔ q x) :
    count xs p = count xs q := total_congr_on fun x hx => indicator_congr (h x hx)

theorem count_once {xs : List α} (hd : xs.Nodup) (hx : x ∈ xs) :
    count xs (fun y => y = x) = 1 := by
  rw [count_length]
  have h := perm_of_mem_iff (nodup_select hd _) (by simp : [x].Nodup) (by
    intro y
    rw [mem_select]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hx, e⟩⟩)
  exact h.length_eq

theorem count_zero {xs : List α} {p : α → Prop} (h : ∀ x ∈ xs, ¬ p x) : count xs p = 0 := by
  have he : count xs p = total xs (fun _ => 0) :=
    total_congr_on fun x hx => by classical simp [indicator, h x hx]
  rw [he, total_const, Nat.mul_zero]

theorem total_scale (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

theorem total_select (xs : List α) (p : α → Prop) (f : α → Nat) :
    total (select xs p) f = total xs (fun x => indicator (p x) * f x) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [select_cons]
    change total _ f = indicator (p x) * f x + total xs (fun x => indicator (p x) * f x)
    rw [← ih]
    by_cases h : p x <;> simp [indicator, h]

theorem count_split_fibres {O : List β} (hn : O.Nodup) {G : List α}
    (f : α → β) (hO : ∀ a ∈ G, f a ∈ O) (p : β → Prop) :
    count G (fun a => p (f a)) = total (select O p) (fun b => count G (fun a => f a = b)) := by
  rw [total_select]
  have hh : total O (fun b => indicator (p b) * count G (fun a => f a = b)) =
      total O (fun b => total G (fun a => indicator (p b) * indicator (f a = b))) := by
    apply total_congr_on
    intro b _
    unfold count
    simp only [Nat.mul_comm (indicator (p b)), ← total_scale]
  rw [hh, total_comm]
  apply total_congr_on
  intro a ha
  by_cases hp : p (f a)
  · have he : total O (fun b => indicator (p b) * indicator (f a = b)) =
        count O (fun b => b = f a) := by
      apply total_congr_on
      intro b _
      classical
      by_cases e : b = f a
      · subst b; simp [indicator, hp]
      · simp [indicator, e, Ne.symm e]
    rw [he, count_once hn (hO a ha)]
    classical simp [indicator, hp]
  · have he : total O (fun b => indicator (p b) * indicator (f a = b)) =
        total O (fun _ => 0) := by
      apply total_congr_on
      intro b _
      classical
      by_cases e : b = f a
      · subst b; simp [indicator, hp]
      · simp [indicator, Ne.symm e]
    rw [he, total_const, Nat.mul_zero]
    classical simp [indicator, hp]

/-- Finite double counting with any number of preimages per template, constant across its orbit. -/
theorem sample_bound {G : List γ} {T : List τ} {O : List α} (hO : O.Nodup)
    (hG : 0 < G.length) (sample : γ → τ → α)
    (hb : ∀ g ∈ G, ∀ t ∈ T, sample g t ∈ O)
    (hu : ∀ t ∈ T, ∀ a ∈ O, ∀ b ∈ O,
      count G (fun g => sample g t = a) = count G (fun g => sample g t = b))
    (p : α → Prop) (k : Nat)
    (hl : ∀ g ∈ G, count T (fun t => p (sample g t)) ≤ k) :
    T.length * count O p ≤ k * O.length := by
  classical
  cases O with
  | nil => simp [count]
  | cons a os =>
    let O := a :: os
    let fibre (t : τ) := count G (fun g => sample g t = a)
    have hmain (t : τ) (ht : t ∈ T) (q : α → Prop) :
        count G (fun g => q (sample g t)) = count O q * fibre t := by
      rw [count_split_fibres hO (fun g => sample g t) (fun g hg => hb g hg t ht), count_length O q]
      rw [← total_const (select O q) (fibre t)]
      apply total_congr_on
      intro b hmem
      exact hu t ht b (mem_select.mp hmem).1 a (.head os)
    have hsize (t : τ) (ht : t ∈ T) : G.length = O.length * fibre t := by
      have h := hmain t ht (fun _ => True)
      simp [count, indicator, total_one] at h
      exact h
    have hmass (t : τ) (ht : t ∈ T) :
        count G (fun g => p (sample g t)) * O.length = count O p * G.length := by
      rw [hmain t ht p, hsize t ht]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hcollapse := total_congr_on (xs := T) (fun t ht => hmass t ht)
    rw [total_scale, total_const] at hcollapse
    have hcomm : total T (fun t => count G (fun g => p (sample g t))) =
        total G (fun g => count T (fun t => p (sample g t))) :=
      total_comm T G (fun t g => indicator (p (sample g t)))
    rw [hcomm] at hcollapse
    have hle := total_mono (f := fun g => count T (fun t => p (sample g t)))
      (g := fun _ => k) hl
    rw [total_const] at hle
    have hm := Nat.mul_le_mul_right O.length hle
    rw [hcollapse] at hm
    apply Nat.le_of_mul_le_mul_left (c := G.length) _ hG
    simpa [O, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

end PairSeat

/- Source module: Paired/Enumeration.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat

structure Listing (α : Type) where
  items : List α
  nodup : items.Nodup
  full : ∀ a, a ∈ items

def CountingPair (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_countingPair {xs : List α} {ys : List β} {a : α} {b : β} :
    (a,b) ∈ CountingPair xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  constructor
  · intro hm
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp he
    cases he
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact List.mem_flatMap.mpr ⟨a, hx, List.mem_map.mpr ⟨b, hy, rfl⟩⟩

theorem nodup_countingPair {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (CountingPair xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have hd := List.nodup_cons.mp hx
    change (ys.map (fun y => (a,y)) ++ CountingPair xs ys).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on _ hy (fun x _ y _ h => congrArg Prod.snd h), ih hd.2, ?_⟩
    intro p hp q hq h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    subst q
    exact hd.1 (mem_countingPair.mp hq).1

theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem total_countingPair (xs : List α) (ys : List β) (f : α × β → Nat) :
    total (CountingPair xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total (ys.map (fun y => (a,y)) ++ CountingPair xs ys) f = _
    simp [total_append, total_map, ih]

@[simp] theorem length_countingPair (xs : List α) (ys : List β) :
    (CountingPair xs ys).length = xs.length * ys.length := by
  rw [← total_one (CountingPair xs ys), total_countingPair]
  simp [total_const]

def Listing.prod (A : Listing α) (B : Listing β) : Listing (α × β) :=
  ⟨CountingPair A.items B.items, nodup_countingPair A.nodup B.nodup,
    fun (a,b) => mem_countingPair.mpr ⟨A.full a, B.full b⟩⟩

def Listing.image (A : Listing α) (f : α → β) (g : β → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ b, f (g b) = b) : Listing β :=
  ⟨A.items.map f, nodup_map_on f A.nodup (fun a _ b _ he => by
      simpa only [hleft] using congrArg g he),
    fun b => List.mem_map.mpr ⟨g b, A.full _, hright b⟩⟩

def Listing.fin (n : Nat) : Listing (Fin n) := ⟨indices n, nodup_indices n, mem_indices⟩

def Listing.bool : Listing Bool where
  items := [false, true]
  nodup := by decide
  full := by intro b; cases b <;> decide

def Listing.functions (A : Listing α) : (n : Nat) → Listing (Fin n → α)
  | 0 => {
      items := [fun x => Fin.elim0 x]
      nodup := by simp
      full := fun f => List.mem_cons.mpr (.inl (funext fun x => Fin.elim0 x)) }
  | n + 1 => (A.prod (A.functions n)).image
      (fun p => Fin.cases p.1 p.2) (fun f => (f 0, fun j => f j.succ))
      (fun (a, f) => by simp)
      (fun f => funext (Fin.cases (by simp) (fun i => by simp)))

noncomputable def Listing.subtype (A : Listing α) (p : α → Prop) : Listing {a // p a} where
  items := (select A.items p).attach.map (fun a => ⟨a.val, (mem_select.mp a.property).2⟩)
  nodup := nodup_map_on _ (nodup_attach (nodup_select A.nodup p)) (fun a _ b _ h =>
    Subtype.ext (congrArg (fun x : {x // p x} => x.val) h))
  full := fun a => by
    let b : {x // x ∈ select A.items p} := ⟨a.val, mem_select.mpr ⟨A.full a.val, a.property⟩⟩
    exact List.mem_map.mpr ⟨b, List.mem_attach _ _, Subtype.ext rfl⟩

theorem Listing.perm_image (A : Listing α) (f g : α → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ a, f (g a) = a) :
    (A.items.map f).Perm A.items :=
  perm_of_mem_iff (A.image f g hleft hright).nodup A.nodup
    (fun a => ⟨fun _ => A.full a, fun _ => (A.image f g hleft hright).full a⟩)

theorem Listing.count_image (A : Listing α) (f g : α → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ a, f (g a) = a) (p : α → Prop) :
    count A.items (fun a => p (f a)) = count A.items p := by
  unfold count
  rw [← total_map A.items f (fun a => indicator (p a))]
  exact total_perm (A.perm_image f g hleft hright) _

structure Bijection (α : Type) where
  f : α → α
  inv : α → α
  left : ∀ a, inv (f a) = a
  right : ∀ a, f (inv a) = a

namespace Bijection

def identity : Bijection α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Bijection α) : Bijection α := ⟨e.inv, e.f, e.right, e.left⟩

def compose (a b : Bijection α) : Bijection α :=
  ⟨fun x => a.f (b.f x), fun x => b.inv (a.inv x),
    fun _ => by simp [a.left, b.left], fun _ => by simp [b.right, a.right]⟩

theorem finj (e : Bijection α) {a b : α} (h : e.f a = e.f b) : a = b := by
  simpa only [e.left] using congrArg e.inv h

theorem iinj (e : Bijection α) {a b : α} (h : e.inv a = e.inv b) : a = b := e.symm.finj h

theorem ext_pair {a b : Bijection α} (h : a.f = b.f) (h' : a.inv = b.inv) : a = b := by
  cases a; cases b; cases h; cases h'; rfl

theorem compose_symm (e a : Bijection α) : e.symm.compose (e.compose a) = a := by
  apply ext_pair <;> funext x <;> simp [compose, symm, e.left]

def swap [DecidableEq α] (a b : α) : Bijection α := by
  let f := fun x => if x = a then b else if x = b then a else x
  have inv : ∀ x, f (f x) = x := by
    intro x
    by_cases hab : a = b
    · subst b; by_cases hx : x = a <;> simp [f, hx]
    · by_cases hx : x = a
      · subst x; simp [f, Ne.symm hab]
      · by_cases hy : x = b <;> simp [f, hx, hy]
  exact ⟨f, f, inv, inv⟩

@[simp] theorem swap_first [DecidableEq α] (a b : α) : (swap a b).f a = b := by
  simp [swap]

def extend (e : Bijection (Fin n)) : Bijection (Fin (n + 1)) :=
  ⟨Fin.cases 0 (fun i => (e.f i).succ), Fin.cases 0 (fun i => (e.inv i).succ),
    Fin.cases (by simp) (fun i => by simp [e.left]),
    Fin.cases (by simp) (fun i => by simp [e.right])⟩

noncomputable def finListing (n : Nat) : Listing (Bijection (Fin n)) :=
  let F := (Listing.fin n).functions n
  let valid (p : (Fin n → Fin n) × (Fin n → Fin n)) :=
    (∀ a, p.2 (p.1 a) = a) ∧ (∀ a, p.1 (p.2 a) = a)
  ((F.prod F).subtype valid).image
    (fun p => ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩)
    (fun e => ⟨(e.f,e.inv), ⟨e.left,e.right⟩⟩)
    (fun p => by cases p; rfl) (fun e => by cases e; rfl)

end Bijection

theorem finColourTransport {α : Type} {n : Nat} (f g : Fin n → α)
    (h : ∀ c, count (indices n) (fun a => f a = c) = count (indices n) (fun a => g a = c)) :
    ∃ B : Bijection (Fin n), ∀ a, g (B.f a) = f a := by
  classical
  induction n with
  | zero => exact ⟨Bijection.identity, fun a => Fin.elim0 a⟩
  | succ n ih =>
    have hex : ∃ a : Fin (n+1), g a = f 0 := by
      apply Classical.byContradiction
      intro hn
      have hzero := count_zero (xs := indices (n+1)) (p := fun a => g a = f 0)
        (fun a _ he => hn ⟨a, he⟩)
      have hpos := h (f 0)
      rw [hzero] at hpos
      change indicator (f 0 = f 0) + _ = 0 at hpos
      simp [indicator] at hpos
    obtain ⟨a₀, ha₀⟩ := hex
    let e := Bijection.swap (0 : Fin (n+1)) a₀
    let g' := fun a => g (e.f a)
    have hfirst : g' 0 = f 0 := by simpa [g', e] using ha₀
    have hcounts (c : α) : count (indices n) (fun a => f a.succ = c) =
        count (indices n) (fun a => g' a.succ = c) := by
      have he := (Listing.fin (n+1)).count_image e.f e.inv e.left e.right (fun a => g a = c)
      change count (indices (n+1)) (fun a => g' a = c) = _ at he
      have hc := (h c).trans he.symm
      change indicator (f 0 = c) + total ((indices n).map Fin.succ) (fun a => indicator (f a = c)) =
        indicator (g' 0 = c) + total ((indices n).map Fin.succ) (fun a => indicator (g' a = c)) at hc
      rw [hfirst, total_map, total_map] at hc
      exact Nat.add_left_cancel hc
    obtain ⟨E, hE⟩ := ih (fun i => f i.succ) (fun i => g' i.succ) hcounts
    refine ⟨e.compose E.extend, Fin.cases ?_ (fun i => ?_)⟩
    · exact hfirst
    · simpa [Bijection.compose, Bijection.extend, g'] using hE i
end PairSeat

/- Source module: Paired/Circle.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
namespace Circle

/-- Forward distance. The comparisons expose only linear arithmetic to the kernel proof. -/
def distance (a b : Fin n) : Nat :=
  if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

def Contains (a : Fin n) (h : Nat) (x : Fin n) : Prop := distance a x < h

def Intersects (a b : Fin n) (u v : Nat) : Prop := ∃ x, Contains a u x ∧ Contains b v x

theorem distance_self (a : Fin n) : distance a a = 0 := by simp [distance]

theorem distance_lt (a b : Fin n) : distance a b < n := by
  have ha := a.isLt
  have hb := b.isLt
  unfold distance
  split <;> omega

theorem distance_inj_right {a x y : Fin n} (h : distance a x = distance a y) : x = y := by
  apply Fin.ext
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  unfold distance at h
  split at h <;> split at h <;> omega

theorem distance_inj_left {a x y : Fin n} (h : distance x a = distance y a) : x = y := by
  apply Fin.ext
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  unfold distance at h
  split at h <;> split at h <;> omega

theorem distance_add (a b c : Fin n) :
    distance a b + distance b c = distance a c ∨
    distance a b + distance b c = n + distance a c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold distance
  split <;> split <;> split <;> omega

theorem intersects_implies {a b : Fin n} {u v : Nat} (h : Intersects a b u v) :
    distance a b < u ∨ distance b a < v := by
  obtain ⟨x, hx, hy⟩ := h
  have ha := a.isLt
  have hb := b.isLt
  have hxx := x.isLt
  unfold Contains at hx hy
  unfold distance at hx hy ⊢
  split at hx <;> split at hy <;> split <;> split <;> omega

theorem count_intervals {xs : List (Fin n)} (hn : xs.Nodup) {h : Nat}
    (hh : 0 < h) (hbound : 2 * h ≤ n)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, Intersects a b h h) : xs.length ≤ h := by
  classical
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    let ys := a :: xs
    have hstart : ∀ x ∈ ys, distance a x < h ∨ distance x a < h :=
      fun x hx => intersects_implies (hi a (.head _) x hx)
    let code (x : Fin n) : Nat :=
      if distance a x < h then distance a x else h - distance x a
    have hb (x : Fin n) (hx : x ∈ ys) : code x < h := by
      unfold code
      split
      · assumption
      · rename_i hn
        have hr := (hstart x hx).resolve_left hn
        have hp : distance x a ≠ 0 := by
          intro he
          have hxa := distance_inj_left (a := a) (he.trans (distance_self a).symm)
          subst x
          exact hn (by simpa [distance_self] using hh)
        omega
    have opposite (x y : Fin n) (hx : x ∈ ys) (hy : y ∈ ys)
        (hxf : distance a x < h) (hyr : ¬ distance a y < h)
        (he : distance a x = h - distance y a) : False := by
      have hya := (hstart y hy).resolve_left hyr
      have hxy := intersects_implies (hi x hx y hy)
      have hdx := distance_lt y x
      have hdy := distance_lt x y
      have hd := distance_add y a x
      have heq : distance y x = h := by omega
      have hs := distance_add x y x
      rw [distance_self, heq] at hs
      omega
    have hcode (x y : Fin n) (hx : x ∈ ys) (hy : y ∈ ys) (he : code x = code y) : x = y := by
      unfold code at he
      split at he <;> rename_i hhx <;> split at he <;> rename_i hhy
      · exact distance_inj_right he
      · exact False.elim (opposite x y hx hy hhx hhy he)
      · exact False.elim (opposite y x hy hx hhy hhx he.symm)
      · have hx' := (hstart x hx).resolve_left hhx
        have hy' := (hstart y hy).resolve_left hhy
        exact distance_inj_left (a := a) (by omega)
    have hm := nodup_map_on code hn (fun x hx y hy => hcode x y hx hy)
    have hlen := length_le_of_subset hm (ys := List.range h) (fun u hu => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact List.mem_range.mpr (hb x hx))
    simpa using hlen

end Circle
end PairSeat

/- Source module: Paired/PairedCircle.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
namespace Circle

theorem small_dvd_zero {n : Nat} {z : Int} (hlo : -(n : Int) < z)
    (hhi : z < n) (hd : (n : Int) ∣ z) : z = 0 := by
  by_cases hp : 0 < z
  · have := Int.le_of_dvd hp hd
    omega
  · by_cases hn : z < 0
    · have hp' : 0 < -z := by omega
      have := Int.le_of_dvd hp' (Int.dvd_neg.mpr hd)
      omega
    · omega

theorem distance_congr (a b : Fin n) :
    (n : Int) ∣ (distance a b : Int) - ((b.val : Int) - a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold distance
  split
  · rw [show ((b.val - a.val : Nat) : Int) - ((b.val : Int) - a.val) = 0 by omega]
    exact Int.dvd_zero _
  · rw [show ((n + b.val - a.val : Nat) : Int) - ((b.val : Int) - a.val) = n by omega]
    exact Int.dvd_refl _

def BoundedDifference (a b : Fin n) (lo hi : Int) : Prop :=
  ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ (n : Int) ∣ z - ((b.val : Int) - a.val)

/-- A short cyclic difference interval bounds the combined size of its two nonempty sides. -/
theorem cross_interval_bound {X Y : List (Fin n)} (hx : X.Nodup) (hy : Y.Nodup)
    (hxne : X ≠ []) (hyne : Y ≠ []) {lo hi : Int}
    (hshort : 2 * (hi - lo) < n)
    (hd : ∀ a ∈ X, ∀ b ∈ Y, BoundedDifference a b lo hi) :
    X.length + Y.length ≤ (hi - lo + 2).toNat := by
  classical
  have hxatt : X.attach ≠ [] := by
    intro he
    apply hxne
    apply list_nil_of_length_zero
    simpa [he] using (List.length_attach (l := X)).symm
  have hyatt : Y.attach ≠ [] := by
    intro he
    apply hyne
    apply list_nil_of_length_zero
    simpa [he] using (List.length_attach (l := Y)).symm
  let TX := {a // a ∈ X}
  let TY := {b // b ∈ Y}
  obtain ⟨x₀, _, _⟩ := exists_least_int X.attach hxatt (fun _ => 0)
  obtain ⟨y₀, _, _⟩ := exists_least_int Y.attach hyatt (fun _ => 0)
  let off (a : TX) (b : TY) : Int := Classical.choose (hd _ a.property _ b.property)
  have spec (a : TX) (b : TY) : lo ≤ off a b ∧ off a b ≤ hi ∧
      (n : Int) ∣ off a b - ((b.val.val : Int) - a.val.val) :=
    Classical.choose_spec (hd _ a.property _ b.property)
  let LX (a : TX) : Int := off x₀ y₀ - off a y₀
  let LY (b : TY) : Int := off x₀ b
  have congrX (a : TX) : (n : Int) ∣ LX a - ((a.val.val : Int) - x₀.val.val) := by
    have h := Int.dvd_sub (spec x₀ y₀).2.2 (spec a y₀).2.2
    unfold LX
    rw [show off x₀ y₀ - off a y₀ - ((a.val.val : Int) - x₀.val.val) =
      (off x₀ y₀ - ((y₀.val.val : Int) - x₀.val.val)) -
      (off a y₀ - ((y₀.val.val : Int) - a.val.val)) by omega]
    exact h
  have injX (a a' : TX) (h : LX a = LX a') : a = a' := by
    have hdvd := Int.dvd_sub (congrX a) (congrX a')
    rw [show (LX a - ((a.val.val : Int) - x₀.val.val)) -
        (LX a' - ((a'.val.val : Int) - x₀.val.val)) = (a'.val.val : Int) - a.val.val by omega] at hdvd
    have ha := a.val.isLt
    have ha' := a'.val.isLt
    have he := small_dvd_zero (by omega) (by omega) hdvd
    exact Subtype.ext (Fin.ext (by omega))
  have injY (b b' : TY) (h : LY b = LY b') : b = b' := by
    have hdvd := Int.dvd_sub (spec x₀ b).2.2 (spec x₀ b').2.2
    change off x₀ b = off x₀ b' at h
    rw [show (off x₀ b - ((b.val.val : Int) - x₀.val.val)) -
        (off x₀ b' - ((b'.val.val : Int) - x₀.val.val)) = (b'.val.val : Int) - b.val.val by omega] at hdvd
    have hb := b.val.isLt
    have hb' := b'.val.isLt
    have he := small_dvd_zero (by omega) (by omega) hdvd
    exact Subtype.ext (Fin.ext (by omega))
  have diff (a : TX) (b : TY) : LY b - LX a = off a b := by
    have he := Int.dvd_sub (Int.dvd_sub (spec x₀ b).2.2 (congrX a)) (spec a b).2.2
    rw [show (off x₀ b - ((b.val.val : Int) - x₀.val.val)) -
        (LX a - ((a.val.val : Int) - x₀.val.val)) -
        (off a b - ((b.val.val : Int) - a.val.val)) = LY b - LX a - off a b by
      unfold LY; omega] at he
    have h₁ := spec x₀ b
    have h₂ := spec x₀ y₀
    have h₃ := spec a y₀
    have h₄ := spec a b
    dsimp [LY, LX] at he ⊢
    have hz := small_dvd_zero (by omega) (by omega) he
    omega
  obtain ⟨a₀, _, amin⟩ := exists_least_int X.attach hxatt LX
  obtain ⟨b₀, hb₀, bmin⟩ := exists_least_int Y.attach hyatt LY
  let enc (a : TX) (b : TY) : Nat := (LY b - LX a - lo).toNat
  have enc_value (a : TX) (b : TY) : (enc a b : Int) = LY b - LX a - lo := by
    have hh := (spec a b).1
    rw [← diff] at hh
    exact Int.toNat_of_nonneg (by omega)
  have enc_bound (a : TX) (b : TY) : enc a b < (hi - lo + 1).toNat := by
    have hh := (spec a b).2.1
    have hl := (spec a b).1
    have he := enc_value a b
    rw [diff] at he
    omega
  let A := X.attach.map (fun a => enc a b₀)
  let B := (Y.attach.erase b₀).map (fun b => enc a₀ b)
  have dA : A.Nodup := nodup_map_on _ (nodup_attach hx) (fun a _ a' _ he => by
    have h₁ := enc_value a b₀
    have h₂ := enc_value a' b₀
    exact injX a a' (by omega))
  have dB : B.Nodup := nodup_map_on _ ((nodup_attach hy).erase _) (fun b _ b' _ he => by
    have h₁ := enc_value a₀ b
    have h₂ := enc_value a₀ b'
    exact injY b b' (by omega))
  have dAB : (A ++ B).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨dA, dB, ?_⟩
    intro u hu v hv he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    have hne := ((nodup_attach hy).mem_erase_iff.mp hb).1
    have hge := amin a ha
    have hgt : LY b₀ < LY b := by
      have h := bmin b (List.mem_attach _ _)
      have hn : LY b ≠ LY b₀ := fun he => hne (injY _ _ he)
      omega
    have h₁ := enc_value a b₀
    have h₂ := enc_value a₀ b
    omega
  have hn := length_le_of_subset dAB (ys := List.range (hi - lo + 1).toNat) (fun x hx => by
    apply List.mem_range.mpr
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact enc_bound a b₀
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact enc_bound a₀ b)
  simp only [A, B, List.length_append, List.length_map, List.length_erase_of_mem hb₀,
    List.length_attach, List.length_range] at hn
  have hpos : 0 < Y.length := by
    cases h : Y.length
    · exact False.elim (hyne (list_nil_of_length_zero h))
    · omega
  have hlo := (spec x₀ y₀).1
  have hhi := (spec x₀ y₀).2.1
  have hlx : X.attach.length = X.length := List.length_attach
  omega

def Positive (d s : Nat) (i p : Fin n) (side : Bool) : Prop :=
  Contains i (d + s) p ∧ (Contains i d p ∨ side = false)

def Negative (d s : Nat) (i p : Fin n) (side : Bool) : Prop :=
  Contains i (d + s) p ∧ (s ≤ distance i p ∨ side = true)

theorem template_cross {a b : Fin n} {d s : Nat}
    (h : ∃ p side, Positive d s a p side ∧ Negative d s b p side) :
    BoundedDifference a b (1 - ((d + s : Nat) : Int)) ((d : Int) - 1) := by
  obtain ⟨p, side, ⟨hP, hP'⟩, ⟨hM, hM'⟩⟩ := h
  refine ⟨(distance a p : Int) - distance b p, ?_, ?_, ?_⟩
  · unfold Contains at hP hM
    omega
  · unfold Contains at hP hM hP'
    cases side <;> simp at hP' hM' <;> omega
  · have hh := Int.dvd_sub (distance_congr a p) (distance_congr b p)
    rw [show (distance a p : Int) - distance b p - ((b.val : Int) - a.val) =
      ((distance a p : Int) - ((p.val : Int) - a.val)) -
      ((distance b p : Int) - ((p.val : Int) - b.val)) by omega]
    exact hh

theorem paired_template_bound {d s : Nat} (hd : 0 < d) (hn : 2 * (2 * d + s) ≤ n + 1)
    {X Y : List (Fin n)} (hx : X.Nodup) (hy : Y.Nodup)
    (hP : ∀ a ∈ X, ∀ b ∈ X, ∃ p side, Positive d s a p side ∧ Positive d s b p side)
    (hM : ∀ a ∈ Y, ∀ b ∈ Y, ∃ p side, Negative d s a p side ∧ Negative d s b p side)
    (hC : ∀ a ∈ X, ∀ b ∈ Y, ∃ p side, Positive d s a p side ∧ Negative d s b p side) :
    X.length + Y.length ≤ 2 * d + s := by
  have hbound : 2 * (d + s) ≤ n := by omega
  by_cases hxne : X = []
  · subst X
    have h := count_intervals hy (h := d + s) (by omega) hbound (fun a ha b hb => by
      obtain ⟨p, _, hm₁, hm₂⟩ := hM a ha b hb
      exact ⟨p, hm₁.1, hm₂.1⟩)
    simp only [List.length_nil, Nat.zero_add]
    omega
  · by_cases hyne : Y = []
    · subst Y
      have h := count_intervals hx (h := d + s) (by omega) hbound (fun a ha b hb => by
        obtain ⟨p, _, hp₁, hp₂⟩ := hP a ha b hb
        exact ⟨p, hp₁.1, hp₂.1⟩)
      simp only [List.length_nil, Nat.add_zero]
      omega
    · have h := cross_interval_bound hx hy hxne hyne (by omega)
        (fun a ha b hb => template_cross (hC a ha b hb))
      omega

end Circle
end PairSeat

/- Source module: Paired/Seats.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
namespace Circle

def atDistance (a u : Fin n) : Fin n :=
  ⟨if a.val + u.val < n then a.val + u.val else a.val + u.val - n, by
    have ha := a.isLt
    have hu := u.isLt
    split <;> omega⟩

theorem distance_atDistance (a u : Fin n) : distance a (atDistance a u) = u.val := by
  have ha := a.isLt
  have hu := u.isLt
  simp only [distance, atDistance]
  split <;> split <;> omega

def rotation (a : Fin n) : Bijection (Fin n) :=
  ⟨atDistance a, fun j => ⟨distance a j, distance_lt a j⟩,
    fun u => Fin.ext (distance_atDistance a u),
    fun _ => distance_inj_right (distance_atDistance _ _)⟩

theorem count_prefix {n k : Nat} (h : k ≤ n) :
    count (indices n) (fun i => i.val < k) = k := by
  rw [count_length]
  let inc (i : Fin k) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  have hp := perm_of_mem_iff (nodup_select (nodup_indices n) _) 
    (nodup_map_on inc (nodup_indices k) (fun a _ b _ he =>
      Fin.ext (congrArg (fun x : Fin n => x.val) he))) (by
      intro i
      constructor
      · intro hi
        exact List.mem_map.mpr ⟨⟨i.val, (mem_select.mp hi).2⟩, mem_indices _, rfl⟩
      · intro hi
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
        exact mem_select.mpr ⟨mem_indices _, j.isLt⟩)
  simpa using hp.length_eq

theorem count_arc (a : Fin n) {k : Nat} (h : k ≤ n) :
    count (indices n) (Contains a k) = k := by
  let e := rotation a
  have he := (Listing.fin n).count_image e.f e.inv e.left e.right (Contains a k)
  change count (indices n) (fun i => Contains a k (e.f i)) = count (indices n) (Contains a k) at he
  rw [← he]
  calc
    _ = count (indices n) (fun i => i.val < k) := by
      apply count_congr
      intro i _
      simp [Contains, e, rotation, distance_atDistance]
    _ = k := count_prefix h

theorem count_intersection_complement (xs : List α) (p q : α → Prop)
    (h : ∀ a ∈ xs, q a → p a) :
    count xs (fun a => p a ∧ ¬ q a) + count xs q = count xs p := by
  classical
  have h' := total_add xs (fun a => indicator (p a ∧ ¬ q a)) (fun a => indicator (q a))
  unfold count
  rw [← h']
  apply total_congr_on
  intro a ha
  by_cases hp : p a <;> by_cases hq : q a <;> simp [indicator, hp, hq]
  exact False.elim (hp (h a ha hq))

theorem count_band (a : Fin n) {u v : Nat} (h : u ≤ v) (hn : v ≤ n) :
    count (indices n) (fun x => u ≤ distance a x ∧ distance a x < v) = v-u := by
  have hh := count_intersection_complement (indices n) (Contains a v) (Contains a u)
    (fun x _ hx => Nat.lt_of_lt_of_le hx h)
  rw [count_arc a (Nat.le_trans h hn), count_arc a hn] at hh
  have he : count (indices n) (fun x => u ≤ distance a x ∧ distance a x < v) =
      count (indices n) (fun x => Contains a v x ∧ ¬ Contains a u x) := by
    apply count_congr
    intro x _
    unfold Contains
    omega
  omega

def seat (a : Fin n) (side : Bool) : Fin (2*n) :=
  ⟨if side then n + a.val else a.val, by have := a.isLt; cases side <;> simp <;> omega⟩

theorem seat_injective {a b : Fin n} {u v : Bool} (he : seat a u = seat b v) : a = b ∧ u = v := by
  have hv := congrArg Fin.val he
  have ha := a.isLt
  have hb := b.isLt
  cases u <;> cases v <;> simp [seat] at hv <;> (try omega) <;> exact ⟨Fin.ext (by omega), rfl⟩

theorem doubled_arc {n k : Nat} (hk : k ≤ n) {a p : Fin n} {u v : Bool} :
    Contains (seat a u) k (seat p v) ↔
      Contains a k p ∧ (if a.val ≤ p.val then v = u else v = !u) := by
  have ha := a.isLt
  have hp := p.isLt
  cases u <;> cases v <;> by_cases h : a.val ≤ p.val <;>
    simp [Contains, distance, seat, h] <;> (try split) <;> simp_all <;> omega

end Circle
end PairSeat

/- Source module: Paired/Model.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat

/-- The five independent states of the path on an arm after removing the centre. -/
inductive Arm where
  | empty | a | b | leaf | ends
  deriving DecidableEq, Repr

inductive Vertex (m : Nat) where
  | centre
  | a (i : Fin m)
  | b (i : Fin m)
  | leaf (i : Fin m)
  deriving DecidableEq, Repr

def Edge : Vertex m → Vertex m → Prop
  | .centre, .a _ => True
  | .a _, .centre => True
  | .a i, .b j => i = j
  | .b i, .a j => i = j
  | .b i, .leaf j => i = j
  | .leaf i, .b j => i = j
  | _, _ => False

def Arm.hasA : Arm → Prop
  | .a | .ends => True
  | _ => False

def Arm.hasLeaf : Arm → Prop
  | .leaf | .ends => True
  | _ => False

def Arm.size : Arm → Nat
  | .empty => 0
  | .ends => 2
  | _ => 1

def Arm.leafCount : Arm → Nat
  | .leaf | .ends => 1
  | _ => 0

structure Config (m : Nat) where
  centre : Bool
  arm : Fin m → Arm

namespace Config

def Has (A : Config m) : Vertex m → Prop
  | .centre => A.centre = true
  | .a i => (A.arm i).hasA
  | .b i => A.arm i = .b
  | .leaf i => (A.arm i).hasLeaf

def Independent (A : Config m) : Prop :=
  A.centre = true → ∀ i, ¬ (A.arm i).hasA

def rank (A : Config m) : Nat :=
  A.centre.toNat + total (indices m) (fun i => (A.arm i).size)

def leaves (A : Config m) : Nat := total (indices m) (fun i => (A.arm i).leafCount)

def Meets (A B : Config m) : Prop := ∃ v, A.Has v ∧ B.Has v

def Endpoint (A : Config m) : Vertex m → Prop
  | .a i => (A.arm i).hasA
  | .leaf i => (A.arm i).hasLeaf
  | _ => False

def EndpointMeets (A B : Config m) : Prop := ∃ v, A.Endpoint v ∧ B.Endpoint v

theorem independent_iff_edge (A : Config m) :
    A.Independent ↔ ∀ u v, A.Has u → A.Has v → ¬ Edge u v := by
  constructor
  · intro h u v hu hv he
    cases u <;> cases v <;> simp only [Edge] at he
    · exact h hu _ hv
    · exact h hv _ hu
    · subst_vars
      simp only [Has] at hu hv
      simp [hv, Arm.hasA] at hu
    · subst_vars
      simp only [Has] at hu hv
      simp [hu, Arm.hasA] at hv
    · subst_vars
      simp only [Has] at hu hv
      simp [hu, Arm.hasLeaf] at hv
    · subst_vars
      simp only [Has] at hu hv
      simp [hv, Arm.hasLeaf] at hu
  · intro h hc i ha
    exact h .centre (.a i) hc ha trivial

def update (A : Config m) (i : Fin m) (s : Arm) : Config m :=
  ⟨A.centre, fun j => if j = i then s else A.arm j⟩

@[simp] theorem update_at (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).arm i = s := by simp [update]

@[simp] theorem update_other (A : Config m) (i j : Fin m) (s : Arm) (h : j ≠ i) :
    (A.update i s).arm j = A.arm j := by simp [update, h]

theorem update_rank (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).rank + (A.arm i).size = A.rank + s.size := by
  have h := total_replace (f := fun j => (A.update i s |>.arm j).size)
    (g := fun j => (A.arm j).size) (nodup_indices m) (mem_indices i)
    (fun j hj => congrArg Arm.size (A.update_other i j s hj))
  simp only [update_at] at h
  unfold rank
  change A.centre.toNat + _ + _ = A.centre.toNat + _ + _
  omega

theorem update_leaves (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).leaves + (A.arm i).leafCount = A.leaves + s.leafCount := by
  simpa only [leaves, update_at] using
    (total_replace (f := fun j => (A.update i s |>.arm j).leafCount)
      (g := fun j => (A.arm j).leafCount) (nodup_indices m) (mem_indices i)
      (fun j hj => congrArg Arm.leafCount (A.update_other i j s hj)))

theorem eq_of_centre_arm {A B : Config m} (hc : A.centre = B.centre)
    (ha : ∀ i, A.arm i = B.arm i) : A = B := by
  cases A; cases B
  cases hc; cases funext ha
  rfl

def ofSet (S : Vertex m → Prop) [DecidablePred S] : Config m :=
  ⟨decide (S .centre), fun i =>
    if S (.b i) then .b
    else if S (.a i) then if S (.leaf i) then .ends else .a
    else if S (.leaf i) then .leaf else .empty⟩

theorem has_ofSet (S : Vertex m → Prop) [DecidablePred S]
    (hS : ∀ u v, S u → S v → ¬ Edge u v) (v : Vertex m) :
    (ofSet S).Has v ↔ S v := by
  cases v with
  | centre => simp [Has, ofSet]
  | a i =>
    by_cases hb : S (.b i)
    · have ha : ¬ S (.a i) := fun h => hS (.a i) (.b i) h hb rfl
      simp [Has, ofSet, hb, ha, Arm.hasA]
    · by_cases ha : S (.a i) <;> by_cases hl : S (.leaf i) <;>
        simp [Has, ofSet, hb, ha, hl, Arm.hasA]
  | b i =>
    by_cases hb : S (.b i) <;> by_cases ha : S (.a i) <;>
      by_cases hl : S (.leaf i) <;> simp [Has, ofSet, hb, ha, hl]
  | leaf i =>
    by_cases hb : S (.b i)
    · have hl : ¬ S (.leaf i) := fun h => hS (.b i) (.leaf i) hb h rfl
      simp [Has, ofSet, hb, hl, Arm.hasLeaf]
    · by_cases ha : S (.a i) <;> by_cases hl : S (.leaf i) <;>
        simp [Has, ofSet, hb, ha, hl, Arm.hasLeaf]

end Config
end PairSeat

/- Source module: Paired/Symmetry.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
open Config

inductive Shape where
  | empty | middle | single | double
  deriving DecidableEq

def Arm.shape : Arm → Shape
  | .empty => .empty
  | .b => .middle
  | .a | .leaf => .single
  | .ends => .double

def Arm.flip : Arm → Arm
  | .a => .leaf
  | .leaf => .a
  | other => other

def Arm.flipIf (b : Bool) (state : Arm) : Arm := if b then state.flip else state

def Arm.hasEnd (state : Arm) (side : Bool) : Prop := if side then state.hasLeaf else state.hasA

@[simp] theorem flipIf_shape (b : Bool) (state : Arm) : (state.flipIf b).shape = state.shape := by
  cases state <;> cases b <;> rfl

theorem flipIf_end (b side : Bool) (state : Arm) :
    (state.flipIf b).hasEnd side ↔ state.hasEnd (b ^^ side) := by
  cases state <;> cases b <;> cases side <;> rfl

theorem flipIf_comp (state : Arm) (b c : Bool) :
    (state.flipIf c).flipIf b = state.flipIf (b ^^ c) := by
  cases state <;> cases b <;> cases c <;> rfl

noncomputable def Profile (A : Config m) (s : Shape) : Nat :=
  count (indices m) (fun i => (A.arm i).shape = s)

structure Chart (m : Nat) where
  perm : Bijection (Fin m)
  flips : Fin m → Bool

namespace Chart

def identity : Chart m := ⟨Bijection.identity, fun _ => false⟩

def symm (e : Chart m) : Chart m := ⟨e.perm.symm, fun i => e.flips (e.perm.f i)⟩

def compose (e g : Chart m) : Chart m :=
  ⟨e.perm.compose g.perm, fun i => e.flips i ^^ g.flips (e.perm.inv i)⟩

theorem compose_symm (e g : Chart m) : e.symm.compose (e.compose g) = g := by
  cases g with
  | mk gp gf =>
    have hp := Bijection.compose_symm e.perm gp
    have hf : (fun i => e.flips (e.perm.f i) ^^
        (e.flips (e.perm.f i) ^^ gf (e.perm.inv (e.perm.f i)))) = gf := by
      funext i
      rw [e.perm.left]
      cases e.flips (e.perm.f i) <;> cases gf i <;> rfl
    unfold compose symm
    change (Chart.mk (e.perm.symm.compose (e.perm.compose gp)) (fun i =>
      e.flips (e.perm.f i) ^^ (e.flips (e.perm.f i) ^^ gf (e.perm.inv (e.perm.f i))))) = Chart.mk gp gf
    rw [hp, hf]

theorem symm_symm (e : Chart m) : e.symm.symm = e := by
  cases e with
  | mk p f =>
    have hp : p.symm.symm = p := by cases p; rfl
    have hf : (fun i => f (p.f (p.inv i))) = f := funext (fun i => by rw [p.right])
    change Chart.mk p.symm.symm (fun i => f (p.f (p.inv i))) = Chart.mk p f
    rw [hp, hf]

noncomputable def listing (m : Nat) : Listing (Chart m) :=
  ((Bijection.finListing m).prod (Listing.bool.functions m)).image
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.perm,c.flips)) (fun _ => rfl) (fun _ => rfl)

def apply (e : Chart m) (A : Config m) : Config m :=
  ⟨A.centre, fun i => (A.arm (e.perm.inv i)).flipIf (if A.centre then false else e.flips i)⟩

@[simp] theorem apply_centre (e : Chart m) (A : Config m) : (e.apply A).centre = A.centre := rfl

theorem apply_compose (e g : Chart m) (A : Config m) :
    (e.compose g).apply A = e.apply (g.apply A) := by
  refine eq_of_centre_arm (show ((e.compose g).apply A).centre = (e.apply (g.apply A)).centre from rfl) ?_
  intro i
  change (A.arm (g.perm.inv (e.perm.inv i))).flipIf
      (if A.centre then false else e.flips i ^^ g.flips (e.perm.inv i)) =
    ((A.arm (g.perm.inv (e.perm.inv i))).flipIf (if A.centre then false else g.flips (e.perm.inv i))).flipIf
      (if A.centre then false else e.flips i)
  rw [flipIf_comp]
  cases A.centre <;> rfl

theorem apply_symm (e : Chart m) (A : Config m) : e.symm.apply (e.apply A) = A := by
  refine eq_of_centre_arm (show (e.symm.apply (e.apply A)).centre = A.centre from rfl) ?_
  intro i
  change ((A.arm (e.perm.inv (e.perm.f i))).flipIf (if A.centre then false else e.flips (e.perm.f i))).flipIf
    (if A.centre then false else e.flips (e.perm.f i)) = A.arm i
  rw [e.perm.left, flipIf_comp]
  cases A.centre <;> cases e.flips (e.perm.f i) <;> rfl

theorem apply_independent (e : Chart m) {A : Config m} (h : A.Independent) : (e.apply A).Independent := by
  intro hcentre i
  change A.centre = true at hcentre
  simpa [apply, hcentre, Arm.flipIf] using h hcentre (e.perm.inv i)

theorem apply_profile (e : Chart m) (A : Config m) (s : Shape) : Profile (e.apply A) s = Profile A s := by
  have h := (Listing.fin m).count_image e.perm.inv e.perm.f e.perm.right e.perm.left
    (fun i => (A.arm i).shape = s)
  unfold Profile
  change count (indices m) (fun i => (A.arm (e.perm.inv i)).shape = s) =
    count (indices m) (fun i => (A.arm i).shape = s) at h
  rw [← h]
  apply count_congr
  intro i _
  simp [apply]

theorem profile_transport {A B : Config m} (ha : A.Independent) (hb : B.Independent)
    (hc : A.centre = B.centre) (h : ∀ s, Profile A s = Profile B s) : ∃ e : Chart m, e.apply A = B := by
  obtain ⟨p, hp⟩ := finColourTransport (fun i => (B.arm i).shape) (fun i => (A.arm i).shape)
    (fun s => (h s).symm)
  let e : Chart m := ⟨p.symm, fun i => decide (A.arm (p.f i) ≠ B.arm i)⟩
  refine ⟨e, eq_of_centre_arm hc (fun i => ?_)⟩
  have hs := hp i
  have hai : A.centre = true → ¬ (A.arm (p.f i)).hasA := fun ht => ha ht _
  have hbi : A.centre = true → ¬ (B.arm i).hasA := fun ht => hb (hc.symm ▸ ht) _
  change (A.arm (p.f i)).flipIf
    (if A.centre then false else decide (A.arm (p.f i) ≠ B.arm i)) = B.arm i
  cases he : A.centre <;> cases hA : A.arm (p.f i) <;> cases hB : B.arm i <;>
    simp [he, hA, hB, Arm.shape, Arm.hasA, Arm.flipIf, Arm.flip] at hs hai hbi ⊢

theorem uniform {A B C : Config m} (e : Chart m) (he : e.apply B = C) :
    count (listing m).items (fun g => g.apply A = B) =
      count (listing m).items (fun g => g.apply A = C) := by
  have h := (listing m).count_image (fun g => e.compose g) (fun g => e.symm.compose g)
    (compose_symm e) (fun g => by simpa only [symm_symm] using compose_symm e.symm g)
    (fun g => g.apply A = C)
  rw [← h]
  apply count_congr
  intro g _
  rw [apply_compose, ← he]
  exact ⟨congrArg e.apply, fun h => by
    have h' := congrArg e.symm.apply h
    simpa only [apply_symm] using h'⟩

theorem endpoint_witness {A B : Config m} (e : Chart m) (hc : A.centre = B.centre)
    (hm : (e.apply A).EndpointMeets (e.apply B)) :
    ∃ i side, (A.arm i).hasEnd side ∧ (B.arm i).hasEnd side := by
  obtain ⟨v, hA, hB⟩ := hm
  cases v with
  | centre => exact False.elim hA
  | b _ => exact False.elim hA
  | a i =>
    change ((e.apply A).arm i).hasEnd false at hA
    change ((e.apply B).arm i).hasEnd false at hB
    simp only [apply, flipIf_end, ← hc] at hA hB
    exact ⟨e.perm.inv i, _, hA, hB⟩
  | leaf i =>
    change ((e.apply A).arm i).hasEnd true at hA
    change ((e.apply B).arm i).hasEnd true at hB
    simp only [apply, flipIf_end, ← hc] at hA hB
    exact ⟨e.perm.inv i, _, hA, hB⟩

end Chart
end PairSeat

/- Source module: Paired/Templates.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
open Config Circle

def template (rooted : Bool) (i : Fin m) (t b start stop : Nat) (colour : Fin m → Bool) : Config m :=
  ⟨rooted, fun j =>
    let u := distance i j
    if u < t then
      if start ≤ u ∧ u < stop then .ends else if colour j then .leaf else .a
    else if u < t+b then .b else .empty⟩

theorem template_ends (rooted : Bool) (i : Fin m) (t b start stop : Nat)
    (colour : Fin m → Bool) (j : Fin m) (side : Bool) :
    ((template rooted i t b start stop colour).arm j).hasEnd side ↔
      Contains i t j ∧ ((start ≤ distance i j ∧ distance i j < stop) ∨ colour j = side) := by
  unfold template Contains
  by_cases h : distance i j < t <;> by_cases he : start ≤ distance i j ∧ distance i j < stop <;>
    by_cases hm : distance i j < t+b <;> cases hs : colour j <;> cases side <;>
    simp [h, he, hm, hs, Arm.hasEnd, Arm.hasA, Arm.hasLeaf]

theorem template_independent (i : Fin m) (t b : Nat) :
    (template true i t b 0 0 (fun _ => true)).Independent := by
  intro _ j
  simp only [template]
  by_cases ht : distance i j < t <;> by_cases hb : distance i j < t+b <;>
    simp [ht, hb, Arm.hasA]

theorem template_profile (rooted : Bool) (i : Fin m) (t b start stop : Nat)
    (colour : Fin m → Bool) (hs : start ≤ stop) (ht : stop ≤ t) (hm : t+b ≤ m) :
    Profile (template rooted i t b start stop colour) .empty = m-(t+b) ∧
    Profile (template rooted i t b start stop colour) .middle = b ∧
    Profile (template rooted i t b start stop colour) .single = t-(stop-start) ∧
    Profile (template rooted i t b start stop colour) .double = stop-start := by
  let A := template rooted i t b start stop colour
  have local_shape (j : Fin m) (s : Shape) : (A.arm j).shape = s ↔
    match s with
    | .empty => ¬ Contains i (t+b) j
    | .middle => t ≤ distance i j ∧ distance i j < t+b
    | .single => Contains i t j ∧ ¬ (start ≤ distance i j ∧ distance i j < stop)
    | .double => start ≤ distance i j ∧ distance i j < stop := by
    have hv (h : distance i j < stop) : distance i j < t := by omega
    have hv' (h : distance i j < t) : distance i j < t+b := by omega
    cases s <;> by_cases hp : distance i j < t <;> by_cases hb : distance i j < t+b <;>
      by_cases hh : start ≤ distance i j ∧ distance i j < stop <;> cases hc : colour j <;>
      simp [A, template, Contains, Arm.shape, hp, hb, hh, hc] <;> omega
  have hD := count_band i hs (show stop ≤ m by omega)
  have hB := count_band i (show t ≤ t+b by omega) hm
  have hT := count_arc i (show t ≤ m by omega)
  have hTB := count_arc i hm
  have hS := count_intersection_complement (indices m) (Contains i t)
    (fun j => start ≤ distance i j ∧ distance i j < stop) (fun j _ h =>
      show distance i j < t from by omega)
  have hE := count_intersection_complement (indices m) (fun _ => True) (Contains i (t+b)) (fun _ _ _ => trivial)
  have hTrue : count (indices m) (fun _ => True) = m := by simp [count, indicator]
  rw [hTrue] at hE
  simp only [true_and] at hE
  have identify (s : Shape) : Profile A s = count (indices m) (fun j =>
    match s with
    | .empty => ¬ Contains i (t+b) j
    | .middle => t ≤ distance i j ∧ distance i j < t+b
    | .single => Contains i t j ∧ ¬ (start ≤ distance i j ∧ distance i j < stop)
    | .double => start ≤ distance i j ∧ distance i j < stop) :=
    count_congr (fun j _ => local_shape j s)
  change Profile A .empty = _ ∧ Profile A .middle = _ ∧ Profile A .single = _ ∧ Profile A .double = _
  rw [identify .empty, identify .middle, identify .single, identify .double]
  simp only at *
  omega

def rootSample (k b : Nat) (i : Fin m) : Config m := template true i k b 0 0 (fun _ => true)

def singleSample (k b : Nat) (i : Fin m) (side : Bool) : Config m :=
  template false i k b 0 0 (fun j => if i.val ≤ j.val then side else !side)

def mixedSample (d s b : Nat) (i : Fin m) (side : Bool) : Config m :=
  if side then template false i (d+s) b s (d+s) (fun _ => true)
  else template false i (d+s) b 0 d (fun _ => false)

theorem rootSample_ends (k b : Nat) (i p : Fin m) (side : Bool) :
    ((rootSample k b i).arm p).hasEnd side ↔ Contains i k p ∧ side = true := by
  rw [rootSample, template_ends]
  simp

theorem singleSample_ends {k : Nat} (hk : k ≤ m) (b : Nat) (i p : Fin m) (u v : Bool) :
    ((singleSample k b i u).arm p).hasEnd v ↔ Contains (seat i u) k (seat p v) := by
  rw [singleSample, template_ends, doubled_arc hk]
  by_cases h : i.val ≤ p.val <;> simp [h, eq_comm]

theorem mixedSample_ends (d s b : Nat) (i p : Fin m) (side : Bool) :
    (((mixedSample d s b i false).arm p).hasEnd side ↔ Positive d s i p side) ∧
    (((mixedSample d s b i true).arm p).hasEnd side ↔ Negative d s i p side) := by
  constructor
  · simp only [mixedSample, Bool.false_eq_true, ite_false, template_ends, Positive]
    simp [Contains, eq_comm]
  · simp only [mixedSample, ite_true, template_ends, Negative]
    unfold Contains
    cases side <;> simp <;> omega

def pairIndices (m : Nat) : List (Fin m × Bool) := CountingPair (indices m) Listing.bool.items

theorem nodup_pairIndices (m : Nat) : (pairIndices m).Nodup :=
  nodup_countingPair (nodup_indices m) Listing.bool.nodup

@[simp] theorem length_pairIndices (m : Nat) : (pairIndices m).length = 2 * m := by
  simp [pairIndices, Listing.bool, Nat.mul_comm]

theorem count_pairIndices (p : Fin m × Bool → Prop) :
    count (pairIndices m) p = count (indices m) (fun i => p (i,false)) +
      count (indices m) (fun i => p (i,true)) := by
  unfold count pairIndices
  rw [total_countingPair, total_comm]
  simp [Listing.bool]

def EndMeet (A B : Config m) : Prop := ∃ i side, (A.arm i).hasEnd side ∧ (B.arm i).hasEnd side

theorem endMeet_of_endpoint {A B : Config m} (h : A.EndpointMeets B) : EndMeet A B := by
  obtain ⟨v, hA, hB⟩ := h
  cases v with
  | centre => exact False.elim hA
  | b _ => exact False.elim hA
  | a i => exact ⟨i, false, hA, hB⟩
  | leaf i => exact ⟨i, true, hA, hB⟩

theorem root_sample_bound {k b : Nat} (hk : 0 < k) (hm : 2*k ≤ m) (p : Fin m → Prop)
    (h : ∀ i j, p i → p j → EndMeet (rootSample k b i) (rootSample k b j)) :
    count (indices m) p ≤ k := by
  rw [count_length]
  apply count_intervals (nodup_select (nodup_indices m) _) hk hm
  intro i hi j hj
  obtain ⟨x, side, h₁, h₂⟩ := h i j (mem_select.mp hi).2 (mem_select.mp hj).2
  exact ⟨x, ((rootSample_ends _ _ _ _ _).mp h₁).1, ((rootSample_ends _ _ _ _ _).mp h₂).1⟩

theorem single_sample_bound {k b : Nat} (hk : 0 < k) (hm : k ≤ m) (p : Fin m × Bool → Prop)
    (h : ∀ i j, p i → p j → EndMeet (singleSample k b i.1 i.2) (singleSample k b j.1 j.2)) :
    count (pairIndices m) p ≤ k := by
  rw [count_length]
  let seatOf (i : Fin m × Bool) := seat i.1 i.2
  have hn := nodup_map_on seatOf (nodup_select (nodup_pairIndices m) p)
    (fun i _ j _ he => by
      have h := seat_injective he
      exact Prod.ext h.1 h.2)
  have hc := count_intervals hn hk (show 2*k ≤ 2*m by omega) (by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    obtain ⟨z, side, h₁, h₂⟩ := h i j (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨seat z side, (singleSample_ends hm _ _ _ _ _).mp h₁,
      (singleSample_ends hm _ _ _ _ _).mp h₂⟩)
  simpa only [List.length_map] using hc

theorem mixed_sample_bound {d s b : Nat} (hd : 0 < d) (hm : 2*(2*d+s) ≤ m+1)
    (p : Fin m × Bool → Prop)
    (h : ∀ i j, p i → p j → EndMeet (mixedSample d s b i.1 i.2) (mixedSample d s b j.1 j.2)) :
    count (pairIndices m) p ≤ 2*d+s := by
  rw [count_pairIndices, count_length, count_length]
  apply paired_template_bound hd hm (nodup_select (nodup_indices m) _) (nodup_select (nodup_indices m) _)
  · intro i hi j hj
    obtain ⟨z, side, h₁, h₂⟩ := h (i,false) (j,false) (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨z, side, (mixedSample_ends _ _ _ _ _ _).1.mp h₁, (mixedSample_ends _ _ _ _ _ _).1.mp h₂⟩
  · intro i hi j hj
    obtain ⟨z, side, h₁, h₂⟩ := h (i,true) (j,true) (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨z, side, (mixedSample_ends _ _ _ _ _ _).2.mp h₁, (mixedSample_ends _ _ _ _ _ _).2.mp h₂⟩
  · intro i hi j hj
    obtain ⟨z, side, h₁, h₂⟩ := h (i,false) (j,true) (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨z, side, (mixedSample_ends _ _ _ _ _ _).1.mp h₁, (mixedSample_ends _ _ _ _ _ _).2.mp h₂⟩

end PairSeat

/- Source module: Paired/Layer.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
open Config

def Arm.endSize : Arm → Nat
  | .ends => 2
  | .a | .leaf => 1
  | _ => 0

theorem profile_sum (A : Config m) :
    Profile A .empty + Profile A .middle + Profile A .single + Profile A .double = m := by
  unfold Profile count
  rw [← total_add, ← total_add, ← total_add]
  calc
    _ = total (indices m) (fun _ => 1) := by
      apply total_congr_on
      intro i _
      classical
      cases he : A.arm i <;> simp [he, indicator, Arm.shape]
    _ = m := (total_one (indices m)).trans (length_indices m)

theorem rank_profile (A : Config m) :
    A.rank = A.centre.toNat + (Profile A .middle + Profile A .single + Profile A .double * 2) := by
  unfold rank Profile count
  apply congrArg (fun z => A.centre.toNat + z)
  rw [← total_scale, ← total_add, ← total_add]
  apply total_congr_on
  intro i _
  classical
  cases he : A.arm i <;> simp [he, indicator, Arm.shape, Arm.size]

theorem endsize_profile (A : Config m) :
    total (indices m) (fun i => (A.arm i).endSize) = Profile A .single + Profile A .double * 2 := by
  unfold Profile count
  rw [← total_scale, ← total_add]
  apply total_congr_on
  intro i _
  classical
  cases he : A.arm i <;> simp [he, indicator, Arm.shape, Arm.endSize]

theorem count_endpoint_incidence (A : Config m) :
    count (pairIndices m) (fun i => (A.arm i.1).hasEnd i.2) = Profile A .single + Profile A .double * 2 := by
  rw [count_pairIndices, ← endsize_profile]
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro i _
  classical
  cases he : A.arm i <;> simp [he, indicator, Arm.hasEnd, Arm.hasA, Arm.hasLeaf, Arm.endSize]

theorem rooted_double {A : Config m} (h : A.Independent) (hc : A.centre = true) :
    Profile A .double = 0 := by
  apply count_zero
  intro i _ hd
  have ha := h hc i
  cases he : A.arm i <;> simp [he, Arm.shape, Arm.hasA] at ha hd

theorem count_rooted_leaves {A : Config m} (h : A.Independent) (hc : A.centre = true) :
    count (indices m) (fun i => A.Has (.leaf i)) = Profile A .single := by
  apply count_congr
  intro i _
  have ha := h hc i
  cases he : A.arm i <;> simp [Has, he, Arm.shape, Arm.hasA, Arm.hasLeaf] at ha ⊢

theorem nonzero_endpoints {A : Config m} (h : A.EndpointMeets A) :
    0 < Profile A .single + Profile A .double * 2 := by
  obtain ⟨i, side, hi, _⟩ := endMeet_of_endpoint h
  rw [← count_endpoint_incidence, count_length]
  have hm : (i,side) ∈ select (pairIndices m) (fun p => (A.arm p.1).hasEnd p.2) :=
    mem_select.mpr ⟨mem_countingPair.mpr ⟨mem_indices i, Listing.bool.full side⟩, hi⟩
  cases he : (select (pairIndices m) (fun p => (A.arm p.1).hasEnd p.2)).length
  · have hh := list_nil_of_length_zero he
    rw [hh] at hm
    cases hm
  · omega

theorem chart_rank (g : Chart m) (A : Config m) : (g.apply A).rank = A.rank := by
  simp only [rank_profile, Chart.apply_centre, Chart.apply_profile]

def Arm.listing : Listing Arm where
  items := [.empty, .a, .b, .leaf, .ends]
  nodup := by decide
  full := by intro x; cases x <;> decide

def Config.listing (m : Nat) : Listing (Config m) :=
  (Listing.bool.prod (Arm.listing.functions m)).image
    (fun p => ⟨p.1,p.2⟩) (fun a => (a.centre,a.arm)) (fun _ => rfl) (fun _ => rfl)

abbrev Layer (m : Nat) := Bool × (Fin (m+1) × (Fin (m+1) × Fin (m+1)))

def layerListing (m : Nat) : Listing (Layer m) :=
  Listing.bool.prod ((Listing.fin (m+1)).prod ((Listing.fin (m+1)).prod (Listing.fin (m+1))))

theorem profile_bound (A : Config m) (s : Shape) : Profile A s ≤ m := by
  unfold Profile
  rw [count_length]
  unfold select
  exact Nat.le_trans List.filter_sublist.length_le (Nat.le_of_eq (length_indices m))

noncomputable def layer (A : Config m) : Layer m :=
  (A.centre, ⟨Profile A .double, Nat.lt_succ_of_le (profile_bound A _)⟩,
    ⟨Profile A .single, Nat.lt_succ_of_le (profile_bound A _)⟩,
    ⟨Profile A .middle, Nat.lt_succ_of_le (profile_bound A _)⟩)

theorem layer_eq {A B : Config m} (hc : A.centre = B.centre)
    (hd : Profile A .double = Profile B .double)
    (hs : Profile A .single = Profile B .single)
    (hb : Profile A .middle = Profile B .middle) : layer A = layer B := by
  apply Prod.ext hc
  apply Prod.ext (Fin.ext hd)
  exact Prod.ext (Fin.ext hs) (Fin.ext hb)

theorem layer_data {A B : Config m} (h : layer A = layer B) :
    A.centre = B.centre ∧ ∀ s, Profile A s = Profile B s := by
  have hc := congrArg (fun l : Layer m => l.1) h
  have hd := congrArg (fun l : Layer m => l.2.1.val) h
  have hs := congrArg (fun l : Layer m => l.2.2.1.val) h
  have hb := congrArg (fun l : Layer m => l.2.2.2.val) h
  change Profile A .double = Profile B .double at hd
  change Profile A .single = Profile B .single at hs
  change Profile A .middle = Profile B .middle at hb
  refine ⟨hc, fun s => ?_⟩
  cases s
  · have hA := profile_sum A
    have hB := profile_sum B
    omega
  · exact hb
  · exact hs
  · exact hd

theorem chart_layer (g : Chart m) (A : Config m) : layer (g.apply A) = layer A :=
  layer_eq (Chart.apply_centre _ _) (Chart.apply_profile _ _ _) (Chart.apply_profile _ _ _)
    (Chart.apply_profile _ _ _)

noncomputable def orbit (A : Config m) : List (Config m) :=
  select (Config.listing m).items (fun B => B.Independent ∧ layer B = layer A)

theorem orbit_mem {A B : Config m} : B ∈ orbit A ↔ B.Independent ∧ layer B = layer A := by
  rw [orbit, mem_select]
  exact ⟨And.right, fun h => ⟨(Config.listing m).full B, h⟩⟩

theorem orbit_nodup (A : Config m) : (orbit A).Nodup := nodup_select (Config.listing m).nodup _

theorem orbit_chart {A B : Config m} (g : Chart m) (hb : B ∈ orbit A) : g.apply B ∈ orbit A :=
  orbit_mem.mpr ⟨g.apply_independent (orbit_mem.mp hb).1, (chart_layer g B).trans (orbit_mem.mp hb).2⟩

theorem orbit_reindex (A : Config m) (g : Chart m) (p : Config m → Prop) :
    count (orbit A) (fun B => p (g.apply B)) = count (orbit A) p := by
  have hinj : ∀ B ∈ orbit A, ∀ C ∈ orbit A, g.apply B = g.apply C → B = C := by
    intro B _ C _ he
    have h := congrArg g.symm.apply he
    simpa only [Chart.apply_symm] using h
  have hp := perm_of_mem_iff (nodup_map_on _ (orbit_nodup A) hinj) (orbit_nodup A) (by
    intro B
    constructor
    · intro h
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h
      exact orbit_chart g hC
    · intro h
      have hB : g.apply (g.symm.apply B) = B := by
        simpa only [Chart.symm_symm] using Chart.apply_symm g.symm B
      exact List.mem_map.mpr ⟨g.symm.apply B, orbit_chart g.symm h, hB⟩)
  unfold count
  rw [← total_map (orbit A) g.apply (fun B => indicator (p B))]
  exact total_perm hp _

end PairSeat

/- Source module: Paired/OrbitCounting.lean -/
/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/

namespace PairSeat
open Config Circle

theorem incidence_balance (O : List α) (U : List β) (p : α → β → Prop) (k f : Nat)
    (hO : ∀ a ∈ O, count U (p a) = k)
    (hU : ∀ b ∈ U, count O (fun a => p a b) = f) :
    U.length * f = O.length * k := by
  have ho := total_congr_on (xs := O) (f := fun a => count U (p a)) (g := fun _ => k) hO
  have hu := total_congr_on (xs := U) (f := fun b => count O (fun a => p a b)) (g := fun _ => f) hU
  rw [total_const] at ho hu
  exact hu.symm.trans ((total_comm O U (fun a b => indicator (p a b))).symm.trans ho)

theorem orbit_endpoint_count (A : Config m) (i j : Fin m) (side : Bool)
    (hc : A.centre = false ∨ side = true) :
    count (orbit A) (fun B => (B.arm i).hasEnd side) = count (orbit A) (fun B => B.Has (.leaf j)) := by
  let g : Chart m := ⟨Bijection.swap j i, fun _ => !side⟩
  have hinv : g.perm.inv j = i := by
    change (Bijection.swap j i).f j = i
    exact Bijection.swap_first j i
  rw [← orbit_reindex A g (fun B => B.Has (.leaf j))]
  apply count_congr
  intro B hB
  have hcentre := (layer_data (orbit_mem.mp hB).2).1
  change (B.arm i).hasEnd side ↔ ((g.apply B).arm j).hasEnd true
  change (B.arm i).hasEnd side ↔ ((B.arm (g.perm.inv j)).flipIf
    (if B.centre then false else !side)).hasEnd true
  rw [flipIf_end, hinv, hcentre]
  rcases hc with hnc | hs
  · cases side <;> simp [hnc]
  · subst side
    cases A.centre <;> rfl

theorem orbit_unrooted_star (A : Config m) (hc : A.centre = false) (j : Fin m) :
    (2*m) * count (orbit A) (fun B => B.Has (.leaf j)) =
      (orbit A).length * (Profile A .single + Profile A .double * 2) := by
  have h := incidence_balance (orbit A) (pairIndices m)
    (fun B u => (B.arm u.1).hasEnd u.2) (Profile A .single + Profile A .double * 2)
    (count (orbit A) (fun B => B.Has (.leaf j)))
    (fun B hB => by
      have hdata := (layer_data (orbit_mem.mp hB).2).2
      rw [count_endpoint_incidence, hdata .single, hdata .double])
    (fun u _ => orbit_endpoint_count A u.1 j u.2 (.inl hc))
  simpa only [length_pairIndices] using h

theorem orbit_rooted_star (A : Config m) (hc : A.centre = true) (j : Fin m) :
    m * count (orbit A) (fun B => B.Has (.leaf j)) = (orbit A).length * Profile A .single := by
  have h := incidence_balance (orbit A) (indices m) (fun B i => B.Has (.leaf i)) (Profile A .single)
    (count (orbit A) (fun B => B.Has (.leaf j)))
    (fun B hB => by
      have hdata := layer_data (orbit_mem.mp hB).2
      rw [count_rooted_leaves (orbit_mem.mp hB).1 (hdata.1.trans hc), hdata.2 .single])
    (fun i _ => orbit_endpoint_count A i j true (.inr rfl))
  simpa only [length_indices] using h

theorem orbit_sampling (A : Config m) (T : List τ) (f : τ → Config m) (k : Nat)
    (hO : ∀ t ∈ T, f t ∈ orbit A) (p : Config m → Prop)
    (hlocal : ∀ g : Chart m, count T (fun t => p (g.apply (f t))) ≤ k) :
    T.length * count (orbit A) p ≤ k * (orbit A).length := by
  have hn : 0 < (Chart.listing m).items.length := by
    have hm := (Chart.listing m).full Chart.identity
    cases he : (Chart.listing m).items.length
    · rw [list_nil_of_length_zero he] at hm
      cases hm
    · omega
  apply sample_bound (orbit_nodup A) hn (fun (g : Chart m) t => g.apply (f t))
    (fun g _ t ht => orbit_chart g (hO t ht)) _ p k (fun g _ => hlocal g)
  intro t _ B hB C hC
  have hb := orbit_mem.mp hB
  have hc := orbit_mem.mp hC
  have hd := layer_data (hb.2.trans hc.2.symm)
  obtain ⟨g, hg⟩ := Chart.profile_transport hb.1 hc.1 hd.1 hd.2
  exact Chart.uniform g hg

theorem profile_template_mem {A : Config m} (i : Fin m) (t b start stop : Nat)
    (colour : Fin m → Bool) (hs : start ≤ stop) (ht : stop ≤ t) (hm : t+b ≤ m)
    (hD : stop-start = Profile A .double) (hS : t-(stop-start) = Profile A .single)
    (hB : b = Profile A .middle) (hind : (template A.centre i t b start stop colour).Independent) :
    template A.centre i t b start stop colour ∈ orbit A := by
  have hp := template_profile A.centre i t b start stop colour hs ht hm
  exact orbit_mem.mpr ⟨hind, layer_eq rfl (hp.2.2.2.trans hD) (hp.2.2.1.trans hS) (hp.2.1.trans hB)⟩

theorem orbit_ekr {F : List (Config m)} {A : Config m} (hA : A ∈ F)
    {r : Nat} (hr : A.rank = r) (ha : A.Independent) (hm : 2*r ≤ m+1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    count (orbit A) (fun B => B ∈ F) ≤ count (orbit A) (fun B => B.Has (.leaf j)) := by
  let d := Profile A .double
  let s := Profile A .single
  let b := Profile A .middle
  have hp : Profile A .empty + b + s + d = m := profile_sum A
  have hR : A.centre.toNat + (b+s+d*2) = r := (rank_profile A).symm.trans hr
  have hpos : 0 < s+d*2 := nonzero_endpoints (hinter A hA A hA)
  have hz : 0 < m := Nat.zero_lt_of_lt j.isLt
  by_cases hc : A.centre = true
  · have hd : d = 0 := rooted_double ha hc
    have hRc : 1 + (b+s+d*2) = r := by simpa [hc, Bool.toNat] using hR
    have hmem (i : Fin m) : rootSample s b i ∈ orbit A := by
      suffices h : template A.centre i s b 0 0 (fun _ => true) ∈ orbit A by
        simpa only [hc, rootSample] using h
      apply profile_template_mem i s b 0 0 (fun _ => true) (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl
      rw [hc]
      exact template_independent _ _ _
    have h := orbit_sampling A (indices m) (rootSample s b) s (fun i _ => hmem i) (fun B => B ∈ F)
      (fun g => root_sample_bound (by omega) (by omega) _ (fun i l hi hl => by
        apply Chart.endpoint_witness g (A := rootSample s b i) (B := rootSample s b l) rfl
        exact hinter _ hi _ hl))
    have hstar := orbit_rooted_star A hc j
    rw [length_indices, Nat.mul_comm s] at h
    change m * count (orbit A) (fun B => B.Has (.leaf j)) = (orbit A).length * s at hstar
    rw [← hstar] at h
    exact Nat.le_of_mul_le_mul_left h hz
  · have hfalse : A.centre = false := Bool.eq_false_iff.mpr hc
    have hRc : b+s+d*2 = r := by simpa [hfalse, Bool.toNat] using hR
    have hstar := orbit_unrooted_star A hfalse j
    change (2*m) * count (orbit A) (fun B => B.Has (.leaf j)) = (orbit A).length * (s+d*2) at hstar
    suffices h : (2*m) * count (orbit A) (fun B => B ∈ F) ≤ (s+d*2) * (orbit A).length by
      rw [Nat.mul_comm (s+d*2), ← hstar] at h
      exact Nat.le_of_mul_le_mul_left h (by omega)
    by_cases hd : d = 0
    · have hmem (i : Fin m × Bool) : singleSample s b i.1 i.2 ∈ orbit A := by
        rw [singleSample, ← hfalse]
        apply profile_template_mem i.1 s b 0 0 _ (by omega) (by omega) (by omega)
          (by omega) (by omega) rfl
        rw [hfalse]
        intro he
        cases he
      have h := orbit_sampling A (pairIndices m) (fun i => singleSample s b i.1 i.2) s
        (fun i _ => hmem i) (fun B => B ∈ F)
        (fun g => single_sample_bound (by omega) (by omega) _ (fun i l hi hl => by
          apply Chart.endpoint_witness g (A := singleSample s b i.1 i.2) (B := singleSample s b l.1 l.2) rfl
          exact hinter _ hi _ hl))
      simpa only [length_pairIndices, hd, Nat.zero_mul, Nat.add_zero] using h
    · have hmem (i : Fin m × Bool) : mixedSample d s b i.1 i.2 ∈ orbit A := by
        cases hi : i.2 <;> simp only [mixedSample, hi, Bool.false_eq_true, ite_false, ite_true]
        · suffices h : template A.centre i.1 (d+s) b 0 d (fun _ => false) ∈ orbit A by
            simpa only [hfalse] using h
          apply profile_template_mem i.1 (d+s) b 0 d _ (by omega) (by omega) (by omega)
            (by omega) (by omega) rfl
          rw [hfalse]; intro he; cases he
        · suffices h : template A.centre i.1 (d+s) b s (d+s) (fun _ => true) ∈ orbit A by
            simpa only [hfalse] using h
          apply profile_template_mem i.1 (d+s) b s (d+s) _ (by omega) (by omega) (by omega)
            (by omega) (by omega) rfl
          rw [hfalse]; intro he; cases he
      have h := orbit_sampling A (pairIndices m) (fun i => mixedSample d s b i.1 i.2) (2*d+s)
        (fun i _ => hmem i) (fun B => B ∈ F)
        (fun g => mixed_sample_bound (by omega) (by omega) _ (fun i l hi hl => by
          have hcentre (u : Fin m × Bool) : (mixedSample d s b u.1 u.2).centre = false := by
            cases hu : u.2 <;> simp [mixedSample, hu, template]
          apply Chart.endpoint_witness g (A := mixedSample d s b i.1 i.2) (B := mixedSample d s b l.1 l.2)
            ((hcentre i).trans (hcentre l).symm)
          exact hinter _ hi _ hl))
      simpa only [length_pairIndices, Nat.mul_comm 2 d, Nat.add_comm (d*2) s] using h

end PairSeat

/- Source module: Paired/Bound.lean -/
namespace PairSeat

/-- Inputs with only the two endpoints of each pair. The auxiliary centre and
middle state of the reused sampling model are not present. -/
def Pure (A : Config m) : Prop :=
  A.centre = false ∧ Profile A .middle = 0

noncomputable def seats (A : Config m) : Nat := Profile A .single + 2 * Profile A .double

theorem pure_independent {A : Config m} (h : Pure A) : A.Independent := by
  intro hc
  have hn := h.1
  simp [hn] at hc

theorem pure_rank {A : Config m} (h : Pure A) : A.rank = seats A := by
  simp [rank_profile, h.1, h.2, Bool.toNat, seats, Nat.mul_comm]

/-- Every intersecting family of pure paired-seat configurations in a layer
is at most the fixed leaf slice of that layer. -/
theorem pure_paired_bound {F : List (Config m)} {A : Config m}
    (hA : A ∈ F) (hp : Pure A) (hm : 2 * seats A ≤ m + 1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    count (orbit A) (fun B => B ∈ F) ≤
      count (orbit A) (fun B => B.Has (.leaf j)) :=
  orbit_ekr hA (pure_rank hp) (pure_independent hp) hm hinter j

theorem pure_paired_ratio {F : List (Config m)} {A : Config m}
    (hA : A ∈ F) (hp : Pure A) (hm : 2 * seats A ≤ m + 1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    (2*m) * count (orbit A) (fun B => B ∈ F) ≤ (orbit A).length * seats A := by
  have h := Nat.mul_le_mul_left (2*m) (pure_paired_bound hA hp hm hinter j)
  rw [orbit_unrooted_star A hp.1 j] at h
  simpa [seats, Nat.mul_comm] using h

end PairSeat

/- Source module: Spider/Model.lean -/
namespace Spider
open PairSeat

inductive Arm where
  | empty | a | b | c | leaf | ac | al | bl
  deriving DecidableEq, Repr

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

def Arm.hasA : Arm → Prop
  | .a | .ac | .al => True
  | _ => False

def Arm.hasB : Arm → Prop
  | .b | .bl => True
  | _ => False

def Arm.hasC : Arm → Prop
  | .c | .ac => True
  | _ => False

def Arm.hasLeaf : Arm → Prop
  | .leaf | .al | .bl => True
  | _ => False

instance (s : Arm) : Decidable s.hasA := by cases s <;> unfold Arm.hasA <;> infer_instance
instance (s : Arm) : Decidable s.hasB := by cases s <;> unfold Arm.hasB <;> infer_instance
instance (s : Arm) : Decidable s.hasC := by cases s <;> unfold Arm.hasC <;> infer_instance
instance (s : Arm) : Decidable s.hasLeaf := by cases s <;> unfold Arm.hasLeaf <;> infer_instance

def Arm.size : Arm → Nat
  | .empty => 0
  | .ac | .al | .bl => 2
  | _ => 1

def Arm.leafCount : Arm → Nat
  | .leaf | .al | .bl => 1
  | _ => 0

def Arm.listing : Listing Arm where
  items := [.empty, .a, .b, .c, .leaf, .ac, .al, .bl]
  nodup := by decide
  full := by intro x; cases x <;> decide

structure Config (m : Nat) where
  centre : Bool
  arm : Fin m → Arm

namespace Config

def Has (A : Config m) : Vertex m → Prop
  | .centre => A.centre = true
  | .a i => (A.arm i).hasA
  | .b i => (A.arm i).hasB
  | .c i => (A.arm i).hasC
  | .leaf i => (A.arm i).hasLeaf

def Independent (A : Config m) : Prop :=
  A.centre = true → ∀ i, ¬ (A.arm i).hasA

def rank (A : Config m) : Nat :=
  A.centre.toNat + total (indices m) (fun i => (A.arm i).size)

def leaves (A : Config m) : Nat :=
  total (indices m) (fun i => (A.arm i).leafCount)

def Meets (A B : Config m) : Prop := ∃ v, A.Has v ∧ B.Has v

theorem independent_iff_edge (A : Config m) :
    A.Independent ↔ ∀ u v, A.Has u → A.Has v → ¬ Edge u v := by
  constructor
  · intro h u v hu hv he
    cases u <;> cases v <;> simp only [Edge] at he
    · exact h hu _ hv
    · exact h hv _ hu
    all_goals
      subst_vars
      simp only [Has] at hu hv
      rename_i i
      cases hstate : A.arm i <;>
        simp_all [Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]
  · intro h hc i ha
    exact h .centre (.a i) hc ha trivial

def update (A : Config m) (i : Fin m) (s : Arm) : Config m :=
  ⟨A.centre, fun j => if j = i then s else A.arm j⟩

@[simp] theorem update_at (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).arm i = s := by simp [update]

@[simp] theorem update_other (A : Config m) (i j : Fin m) (s : Arm) (h : j ≠ i) :
    (A.update i s).arm j = A.arm j := by simp [update, h]

theorem update_rank (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).rank + (A.arm i).size = A.rank + s.size := by
  have h := total_replace (f := fun j => (A.update i s |>.arm j).size)
    (g := fun j => (A.arm j).size) (nodup_indices m) (mem_indices i)
    (fun j hj => congrArg Arm.size (A.update_other i j s hj))
  simp only [update_at] at h
  unfold rank
  change A.centre.toNat + _ + _ = A.centre.toNat + _ + _
  omega

theorem update_leaves (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).leaves + (A.arm i).leafCount = A.leaves + s.leafCount := by
  simpa only [leaves, update_at] using
    (total_replace (f := fun j => (A.update i s |>.arm j).leafCount)
      (g := fun j => (A.arm j).leafCount) (nodup_indices m) (mem_indices i)
      (fun j hj => congrArg Arm.leafCount (A.update_other i j s hj)))

theorem eq_of_centre_arm {A B : Config m} (hc : A.centre = B.centre)
    (ha : ∀ i, A.arm i = B.arm i) : A = B := by
  cases A; cases B
  cases hc; cases funext ha
  rfl

def listing (m : Nat) : Listing (Config m) :=
  (Listing.bool.prod (Arm.listing.functions m)).image
    (fun p => ⟨p.1,p.2⟩) (fun a => (a.centre,a.arm)) (fun _ => rfl) (fun _ => rfl)

def ofSet (S : Vertex m → Prop) [DecidablePred S] : Config m :=
  ⟨decide (S .centre), fun i =>
    if S (.a i) then
      if S (.c i) then .ac else if S (.leaf i) then .al else .a
    else if S (.b i) then
      if S (.leaf i) then .bl else .b
    else if S (.c i) then .c else if S (.leaf i) then .leaf else .empty⟩

private theorem arm_ofSet (S : Vertex m → Prop) [DecidablePred S]
    (hs : ∀ u v, S u → S v → ¬ Edge u v) (i : Fin m) :
    (((ofSet S).arm i).hasA ↔ S (.a i)) ∧
    (((ofSet S).arm i).hasB ↔ S (.b i)) ∧
    (((ofSet S).arm i).hasC ↔ S (.c i)) ∧
    (((ofSet S).arm i).hasLeaf ↔ S (.leaf i)) := by
  have hab (ha : S (.a i)) (hb : S (.b i)) : False := hs _ _ ha hb rfl
  have hbc (hb : S (.b i)) (hc : S (.c i)) : False := hs _ _ hb hc rfl
  have hcl (hc : S (.c i)) (hl : S (.leaf i)) : False := hs _ _ hc hl rfl
  by_cases ha : S (.a i) <;> by_cases hb : S (.b i) <;>
    by_cases hc : S (.c i) <;> by_cases hl : S (.leaf i) <;>
    simp_all [ofSet, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]

theorem has_ofSet (S : Vertex m → Prop) [DecidablePred S]
    (hS : ∀ u v, S u → S v → ¬ Edge u v) (v : Vertex m) :
    (ofSet S).Has v ↔ S v := by
  cases v with
  | centre => simp [Has, ofSet]
  | a i => exact (arm_ofSet S hS i).1
  | b i => exact (arm_ofSet S hS i).2.1
  | c i => exact (arm_ofSet S hS i).2.2.1
  | leaf i => exact (arm_ofSet S hS i).2.2.2

theorem positive_rank_has_vertex {A : Config m} (hr : 0 < A.rank) : ∃ v, A.Has v := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : A.centre = false := Bool.eq_false_iff.mpr (fun h => hn ⟨.centre, h⟩)
  have ha (i : Fin m) : A.arm i = .empty := by
    have h₁ := fun h : A.Has (.a i) => hn ⟨.a i, h⟩
    have h₂ := fun h : A.Has (.b i) => hn ⟨.b i, h⟩
    have h₃ := fun h : A.Has (.c i) => hn ⟨.c i, h⟩
    have h₄ := fun h : A.Has (.leaf i) => hn ⟨.leaf i, h⟩
    cases h : A.arm i <;> simp_all [Has, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]
  simp [rank, hc, Bool.toNat, ha, Arm.size, total_const] at hr

end Config

def projectArm (root : Bool) : Arm → PairSeat.Arm :=
  match root with
  | true => fun s =>
    match s with
    | .b => .a
    | .bl => .ends
    | .leaf | .al => .leaf
    | _ => .empty
  | false => fun s =>
    match s with
    | .a | .ac => .a
    | .al => .ends
    | .leaf | .bl => .leaf
    | _ => .empty

def projection (root : Bool) (A : Config m) : PairSeat.Config m :=
  ⟨false, fun i => projectArm root (A.arm i)⟩

@[simp] theorem projectArm_hasA (root : Bool) (s : Arm) :
    (projectArm root s).hasA ↔ (if root then s.hasB else s.hasA) := by
  cases root <;> cases s <;> rfl

@[simp] theorem projectArm_hasLeaf (root : Bool) (s : Arm) :
    (projectArm root s).hasLeaf ↔ s.hasLeaf := by
  cases root <;> cases s <;> rfl

theorem projection_pure (root : Bool) (A : Config m) : Pure (projection root A) := by
  refine ⟨rfl, ?_⟩
  apply count_zero
  intro i _ h
  change (projectArm root (A.arm i)).shape = .middle at h
  cases root <;> cases ha : A.arm i <;> simp [ha, projectArm, PairSeat.Arm.shape] at h

theorem projection_rank_le (root : Bool) (A : Config m) :
    seats (projection root A) ≤ A.rank := by
  rw [← pure_rank (projection_pure root A)]
  have he : total (indices m) (fun i => (projectArm root (A.arm i)).size) ≤
      total (indices m) (fun i => (A.arm i).size) := by
    apply total_mono
    intro i _
    cases root <;> cases ha : A.arm i <;> simp [ha, projectArm, PairSeat.Arm.size, Arm.size]
  change 0 + total (indices m) (fun i => (projectArm root (A.arm i)).size) ≤ A.rank
  rw [Nat.zero_add]
  exact Nat.le_trans he (Nat.le_add_left _ _)

end Spider

/- Source module: Spider/Compression.lean -/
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

/- Source module: Spider/Projection.lean -/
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

/- Source module: Spider/Completion.lean -/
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
  · rw [completion, ite_eq_left hp]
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
  · rw [completion, ite_eq_right hp]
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
    rw [completion, ite_eq_left hc, List.length_map, ← count_length]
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

/- Source module: Spider/Theorem.lean -/
namespace Spider
open PairSeat Config

noncomputable def rankSets (m r : Nat) : Family m :=
  select (Config.listing m).items (fun A => A.Independent ∧ A.rank = r)

noncomputable def star (r : Nat) (v : Vertex m) : Family m :=
  select (rankSets m r) (fun A => A.Has v)

theorem rankSets_mem {A : Config m} : A ∈ rankSets m r ↔ A.Independent ∧ A.rank = r := by
  rw [rankSets, mem_select]
  exact ⟨And.right, fun h => ⟨(Config.listing m).full A, h⟩⟩

theorem star_mem {A : Config m} {v : Vertex m} : A ∈ star r v ↔
    A.Independent ∧ A.rank = r ∧ A.Has v := by
  rw [star, mem_select, rankSets_mem, and_assoc]

theorem star_nodup (r : Nat) (v : Vertex m) : (star r v).Nodup :=
  nodup_select (nodup_select (Config.listing m).nodup _) _

noncomputable def piece (F : Family m) (root : Bool) : Family m :=
  select F (fun A => A.centre = root)

theorem piece_mem {A : Config m} {F : Family m} {root : Bool} :
    A ∈ piece F root ↔ A ∈ F ∧ A.centre = root := mem_select

theorem piece_good {F : Family m} {r : Nat} (h : Good F r) (root : Bool) :
    Good (piece F root) r :=
  ⟨nodup_select h.1 _, fun A hA => h.2.1 A (piece_mem.mp hA).1,
    fun A hA B hB => h.2.2 A (piece_mem.mp hA).1 B (piece_mem.mp hB).1⟩

theorem piece_length (F : Family m) : (piece F true).length + (piece F false).length = F.length := by
  classical
  induction F with
  | nil => rfl
  | cons a xs ih =>
    unfold piece at ih ⊢
    rw [select_cons, select_cons]
    cases ha : a.centre <;> simp [ha] <;> omega

private theorem all_fibres {O : List β} (hn : O.Nodup) {G : List α} (f : α → β)
    (hO : ∀ a ∈ G, f a ∈ O) :
    G.length = total O (fun b => count G (fun a => f a = b)) := by
  classical
  have h := count_split_fibres hn f hO (fun _ => True)
  have hs : select O (fun _ => True) = O := by
    simp [select]
  rw [hs] at h
  simpa [count, indicator] using h

private theorem count_layers (F : Family m) (root : Bool) : F.length =
    total (PairSeat.layerListing m).items
      (fun key => (select F (fun A => PairSeat.layer (projection root A) = key)).length) := by
  rw [all_fibres (PairSeat.layerListing m).nodup (fun A => PairSeat.layer (projection root A))
    (fun A _ => (PairSeat.layerListing m).full (PairSeat.layer (projection root A)))]
  exact total_congr_on (fun _ _ => count_length _ _)

private theorem pure_on_orbit {P Q : PairSeat.Config m} (hp : PairSeat.Pure P)
    (hQ : Q ∈ PairSeat.orbit P) : PairSeat.Pure Q := by
  have hd := PairSeat.layer_data (PairSeat.orbit_mem.mp hQ).2
  exact ⟨hd.1.trans hp.1, (hd.2 .middle).trans hp.2⟩

/-- Count a piece of a leaf star by complete fibres of the endpoint projection. -/
theorem star_projection_fibres {m r : Nat} (root : Bool) (j : Fin m) (P : PairSeat.Config m) :
    (select (piece (star r (.leaf j)) root) (fun A => projection root A = P)).length =
      indicator (P.Has (.leaf j)) * (completion r root P).length := by
  classical
  have hleaf (A : Config m) (h : projection root A = P) : A.Has (.leaf j) ↔ P.Has (.leaf j) := by
    rw [← h]
    exact (projectArm_hasLeaf root (A.arm j)).symm
  by_cases hp : P.Has (.leaf j)
  · have h := perm_of_mem_iff (nodup_select (nodup_select (star_nodup r (.leaf j)) _) _)
      (completion_nodup r root P) (by
        intro A
        simp only [piece, mem_select, star_mem, completion_mem]
        constructor
        · intro h
          exact ⟨h.1.2, h.1.1.1, h.1.1.2.1, h.2⟩
        · intro h
          exact ⟨⟨⟨h.2.1, h.2.2.1, (hleaf A h.2.2.2).mpr hp⟩, h.1⟩, h.2.2.2⟩)
    simpa [indicator, hp, piece] using h.length_eq
  · have hz := count_zero (xs := piece (star r (.leaf j)) root)
      (fun A hA hQ => hp ((hleaf A hQ).mp (star_mem.mp (piece_mem.mp hA).1).2.2))
    rw [count_length] at hz
    simpa [indicator, hp] using hz

theorem bound_by_projection {F : Family m} {r : Nat} (root : Bool)
    (hg : Good F r) (hc : ∀ A ∈ F, A.centre = root)
    (hbound : 2*r ≤ m+1)
    (hint : ∀ A ∈ F, ∀ B ∈ F, (projection root A).EndpointMeets (projection root B))
    (j : Fin m) :
    F.length ≤ (piece (star r (.leaf j)) root).length := by
  classical
  rw [count_layers F root, count_layers (piece (star r (.leaf j)) root) root]
  apply total_mono
  intro key _
  let f : Config m → PairSeat.Config m := projection root
  let G := select F (fun A => PairSeat.layer (f A) = key)
  let H := select (piece (star r (.leaf j)) root) (fun A => PairSeat.layer (f A) = key)
  change G.length ≤ H.length
  by_cases he : ∃ A ∈ G, True
  · obtain ⟨A, hA, _⟩ := he
    let P := f A
    let O := PairSeat.orbit P
    let PF := F.map f
    let N := (completion r root P).length
    have hAF : A ∈ F := (mem_select.mp hA).1
    have hp : PairSeat.Pure P := projection_pure root A
    have hk : PairSeat.layer P = key := (mem_select.mp hA).2
    have hof (X : Config m) (hx : PairSeat.layer (f X) = key) : f X ∈ O :=
      PairSeat.orbit_mem.mpr ⟨PairSeat.pure_independent (projection_pure root X), hx.trans hk.symm⟩
    have hGo : ∀ X ∈ G, f X ∈ O := fun X hX => hof X (mem_select.mp hX).2
    have hHo : ∀ X ∈ H, f X ∈ O := fun X hX => hof X (mem_select.mp hX).2
    have hunif (Q : PairSeat.Config m) (hQ : Q ∈ O) : (completion r root Q).length = N := by
      exact (completion_uniform r root (PairSeat.orbit_mem.mp hQ).2
        (pure_on_orbit hp hQ).1 (pure_on_orbit hp hQ).2)
    have hGfiber (Q : PairSeat.Config m) (hQ : Q ∈ O) :
        count G (fun X => f X = Q) ≤ indicator (Q ∈ PF) * N := by
      by_cases hmem : Q ∈ PF
      · rw [count_length, indicator, ite_eq_left hmem, Nat.one_mul, ← hunif Q hQ]
        apply length_le_of_subset (nodup_select (nodup_select hg.1 _) _)
        intro X hx
        have hh := mem_select.mp hx
        have hhF := (mem_select.mp hh.1).1
        exact completion_mem.mpr ⟨hc X hhF, (hg.2.1 X hhF).1, (hg.2.1 X hhF).2, hh.2⟩
      · have hz := count_zero (xs := G) (p := fun X => f X = Q) (fun X hx he =>
          hmem (List.mem_map.mpr ⟨X, (mem_select.mp hx).1, he⟩))
        simp [hz, indicator, hmem]
    have hHfiber (Q : PairSeat.Config m) (hQ : Q ∈ O) :
        count H (fun X => f X = Q) = indicator (Q.Has (.leaf j)) * N := by
      have hkey : PairSeat.layer Q = key := (PairSeat.orbit_mem.mp hQ).2.trans hk
      rw [count_length, ← hunif Q hQ, ← star_projection_fibres root j Q]
      apply List.Perm.length_eq
      apply perm_of_mem_iff (nodup_select (nodup_select (nodup_select (star_nodup r (.leaf j)) _) _) _)
        (nodup_select (nodup_select (star_nodup r (.leaf j)) _) _)
      intro X
      simp only [H, mem_select]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(congrArg PairSeat.layer h.2).trans hkey⟩,h.2⟩⟩
    have hpb := PairSeat.pure_paired_bound (F := PF) (A := P)
      (List.mem_map.mpr ⟨A,hAF,rfl⟩) hp (by
        have hle := projection_rank_le root A
        have hr := (hg.2.1 A hAF).2
        change 2 * PairSeat.seats (projection root A) ≤ m+1
        omega) (by
        intro Q hQ R hR
        obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hQ
        obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hR
        exact hint X hX Y hY) j
    rw [all_fibres (PairSeat.orbit_nodup P) f hGo,
      all_fibres (PairSeat.orbit_nodup P) f hHo]
    apply Nat.le_trans (total_mono (xs := O) hGfiber)
    rw [total_congr_on (xs := O) hHfiber, total_scale, total_scale]
    exact Nat.mul_le_mul_right N hpb
  · have hz : G = [] := by
      cases h : G with
      | nil => rfl
      | cons a as => exact False.elim (he ⟨a, h.symm ▸ List.Mem.head _, trivial⟩)
    rw [hz]
    exact Nat.zero_le _

/-- The non-strict Holroyd–Talbot bound, attained at every fixed leaf. -/
theorem holroydTalbot {m r : Nat} (_hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (F : Family m) (hF : F.Nodup)
    (hind : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A.Meets B) (j : Fin m) :
    F.length ≤ (star r (.leaf j)).length := by
  classical
  have hg : Good F r := ⟨hF, hind, fun A hA B hB => by
    by_cases h : A = B
    · subst B
      obtain ⟨v,hv⟩ := Config.positive_rank_has_vertex (A := A) (by
        rw [(hind A hA).2]; omega)
      exact ⟨v,hv,hv⟩
    · exact hinter A hA B hB h⟩
  have hd : 2*r ≤ m+1 := by omega
  obtain ⟨G, hG, hlen, hs⟩ := normalize hg
  have hroot := bound_by_projection true (piece_good hG true)
    (fun A hA => (piece_mem.mp hA).2) hd (fun A hA B hB =>
      rooted_endpoint_intersection hG hs hd (piece_mem.mp hA).1 (piece_mem.mp hB).1
        (piece_mem.mp hA).2 (piece_mem.mp hB).2) j
  obtain ⟨D,hD,hDsize,hDs⟩ := normalizeUnrooted (piece_good hG false)
    (fun A hA => (piece_mem.mp hA).2)
  have hunroot := bound_by_projection false hD hDs.1 hd
    (fun A hA B hB => unrooted_endpoint_intersection hD hDs hA hB) j
  rw [hDsize] at hunroot
  have h := Nat.add_le_add hroot hunroot
  rw [piece_length G, piece_length (star r (.leaf j))] at h
  exact hlen ▸ h

theorem leaf_star_maximum {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (v : Vertex m) (j : Fin m) :
    (star r v).length ≤ (star r (.leaf j)).length :=
  holroydTalbot hm hr hbound (star r v) (star_nodup r v)
    (fun _ hA => ⟨(star_mem.mp hA).1, (star_mem.mp hA).2.1⟩)
    (fun _ hA _ hB _ => ⟨v, (star_mem.mp hA).2.2, (star_mem.mp hB).2.2⟩) j

theorem leaf_star_intersecting (m r : Nat) (j : Fin m) :
    ∀ A ∈ star r (.leaf j), ∀ B ∈ star r (.leaf j), A.Meets B :=
  fun _ ha _ hb => ⟨.leaf j, (star_mem.mp ha).2.2, (star_mem.mp hb).2.2⟩

theorem star_exact (m r : Nat) (j : Fin m) :
    (star r (.leaf j)).length =
      total ((PairSeat.Config.listing m).items)
        (fun P => indicator (P.Has (.leaf j)) *
          ((completion r true P).length + (completion r false P).length)) := by
  classical
  rw [← piece_length (star r (.leaf j))]
  have hf (root : Bool) : (piece (star r (.leaf j)) root).length =
      total (PairSeat.Config.listing m).items
        (fun P => indicator (P.Has (.leaf j)) * (completion r root P).length) := by
    rw [all_fibres (PairSeat.Config.listing m).nodup (projection root)
      (fun A _ => (PairSeat.Config.listing m).full (projection root A))]
    apply total_congr_on
    intro P _
    rw [count_length, star_projection_fibres]
  rw [hf true, hf false, ← total_add]
  exact total_congr_on (fun P _ => (Nat.mul_add _ _ _).symm)

end Spider

/- Source module: Spider/Graph.lean -/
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

abbrev VertexSet (m : Nat) := Vertex m → Prop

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
  exact @ofSet m S (fun v => Classical.propDecidable (S v))

theorem encode_has (S : VertexSet m) (hS : IndependentSet S) (v : Vertex m) :
    (encode S).Has v ↔ S v := by
  exact @has_ofSet m S (fun w => Classical.propDecidable (S w)) hS v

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
  rw [vertexStar, List.length_map]
  simpa only [G, List.length_map] using hbase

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
  rw [vertexStar, List.length_map]
  exact star_exact m r j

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
