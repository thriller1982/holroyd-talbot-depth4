import Spider.Projection
import Spider.Completion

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
    simpa [indicator, hp] using h.length_eq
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
      · rw [count_length, indicator, if_pos hmem, Nat.one_mul, ← hunif Q hQ]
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

