import Curve10RefExact

/-! An order-dependent support cutoff and the closed entropy boundary.
The cutoff is sufficient for the reduction, without a claim of optimality. -/
noncomputable section
open Real Set Finset
namespace Selection

def curve10Limit (β : ℝ) : ℕ :=
  if β ≤ 1/70 ∨ 7/17 ≤ β then 1
  else if β ≤ 1/37 then 1 + rankN (max 8 (√(1.11/β)))
  else 1 + rankN (min 10 (gap9Radius β))

theorem curve10_ref_limit_bound (β : ℝ) :
    0 < curve10Limit β ∧ curve10Limit β ≤ 1 + rankN 10 := by
  rw [curve10Limit]
  split_ifs with h1 h2
  · omega
  · have hb : 1/70 < β := lt_of_not_ge (fun h => h1 (Or.inl h))
    have hp : 0 < β := by linarith only [hb]
    have hs : max 8 (√(1.11/β)) ≤ (10:ℝ) := by
      apply max_le (by norm_num)
      exact sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith only [hb])⟩
    exact ⟨by omega,Nat.add_le_add_left (curve10_ref_rank_mono hs) _⟩
  exact ⟨by omega,Nat.add_le_add_left (curve10_ref_rank_mono (min_le_left _ _)) _⟩

theorem curve10_ref_limit_log (β : ℝ) : log (curve10Limit β) < 53.5 := by
  obtain ⟨h1,h2⟩ := curve10_ref_limit_bound β
  have h3 : (curve10Limit β:ℝ) ≤ 1+(rankN 10:ℝ) := by exact_mod_cast h2
  exact (log_lt_iff_lt_exp (Nat.cast_pos.mpr h1)).mpr (h3.trans_lt curve10_ref_ten)

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.curve10_ref_fine_rank (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/37)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (h3 : 2 < (positiveMasses p).card) :
    (positiveSupport p).card ≤ 1 + rankN (max 8 (√(1.11/(α-1)))) := by
  obtain ⟨i,j,k,hj,hjk,hki,hm'⟩ := (hs.short9_min_shape ha (Or.inl hr) hm).labels h3
  have hd := hs.curve10_ref_ceiling ha hr hj hjk hki hm' hm h3
  have hS : gaussianM p v (-v k) ≤ max 8 (√(1.11/(α-1))) := by
    by_contra! hS
    have h8 := (le_max_left _ _).trans hS.le
    have h9 := (le_max_right _ _).trans hS.le
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) h9 2
    have hb := sub_pos.mpr ha
    rw [sq_sqrt (by positivity), div_le_iff₀ hb] at hsq
    have he : 1.11 ≤ (α-1)*(gaussianM p v (-v k))^2 := by linarith only [hsq]
    exact hs.curve10_ref_block ha hr (Or.inr ⟨h8,he⟩) hd hj hjk hki hm' hm
  have hl (l : Fin n) (h : l ∈ (positiveSupport p).erase j) : p k ≤ p l := by
    rcases mem_erase.mp h with ⟨h1,h2⟩
    by_cases e : l = i
    · exact e.symm ▸ hki.le
    exact (hm' l (mem_positiveSupport.mp h2) e h1).ge
  have hc := rankN_size hs.law (erase_subset j (positiveSupport p))
    (fun l h => hs.rank_le ha (hj.trans hjk) (hl l h)) hS
  rw [card_erase_of_mem (mem_positiveSupport.mpr hj)] at hc
  omega

theorem PriceSolution.curve10_ref_window_big (hs : PriceSolution α h p v) (ha : 1 < α)
    (hn : curve10Limit (α-1) < (positiveSupport p).card)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  rcases le_or_gt (α-1) (1/37) with h37|h37
  · have h2 : (positiveMasses p).card ≤ 2 := by
      rcases le_or_gt (α-1) (1/70) with h70|h70
      · exact hs.curve10_ref_two ha h70 hm
      have he : ¬(α-1 ≤ 1/70 ∨ 7/17 ≤ α-1) := by
        rintro (h|h) <;> linarith only [h,h70,h37]
      rw [curve10Limit,if_neg he,if_pos h37] at hn
      by_contra! h3
      exact hn.not_le (hs.curve10_ref_fine_rank ha h37 hm h3)
    exact ⟨h2,reg8_pattern ha hs.law hs.level h2 (hs.short9_min_shape ha (Or.inl h37) hm)⟩
  have he : smallEnd p := by
    rcases le_or_gt (24/17) α with h24|h24
    · exact hs.local_small_end h24 hm
    have hf : ¬(α-1 ≤ 1/70 ∨ 7/17 ≤ α-1) := by
      rintro (h'|h') <;> linarith only [h37,h24,h']
    rw [curve10Limit,if_neg hf,if_neg (not_le.mpr h37)] at hn
    by_contra hns
    rcases le_total 10 (gap9Radius (α-1)) with h10|h10
    · rw [min_eq_left h10] at hn
      exact hn.not_le (hs.curve10_ref_min_exception ha h37.le hm hns)
    rw [min_eq_right h10] at hn
    exact hn.not_le (hs.gap9_min_exception ha hm hns)
  obtain ⟨h2,hrep⟩ := smallEnd_no_repeat he
  exact ⟨h2,Or.inl (min_left_label ha hs.law hs.level h2 hrep).2⟩

theorem gaussian_curve10_ref_window (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hwin : curve10Limit (α-1) < (positiveSupport p).card ∨
      log (curve10Limit (α-1)) ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  rcases lt_or_ge (curve10Limit (α-1)) (positiveSupport p).card with hn|hn
  · obtain ⟨w,hs⟩ := curve10_face_solution ha hp he hm
    exact hs.curve10_ref_window_big ha hn hm
  have hh := hwin.resolve_left (not_lt.mpr hn)
  have hs := log_le_log (Nat.cast_pos.mpr (support_pos hp))
    (show ((positiveSupport p).card:ℝ) ≤ (curve10Limit (α-1):ℝ) by exact_mod_cast hn)
  have hu := (entropy_eq_log_support_iff hp ha).mp
    (le_antisymm (entropy_le_log_support hp ha) ((hs.trans hh).trans_eq he.symm))
  have eq (i j : Fin n) (hi : 0 < p i) (hj : 0 < p j) : p i = p j :=
    (hu i (mem_positiveSupport.mpr hi)).trans (hu j (mem_positiveSupport.mpr hj)).symm
  have h1 : (positiveMasses p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_positiveMasses.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_positiveMasses.mp hb
    exact eq i j hi hj
  have h2 : (positiveMasses p).card ≤ 2 := by omega
  have hl := min_left_label ha hp he h2 (fun i _ k hi _ _ hik => hik.ne (eq i k hi (hi.trans hik)))
  exact ⟨h2,Or.inl hl.2⟩

theorem gaussian_curve10_ref_window_min (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : log (curve10Limit (α-1)) ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨h2,hc⟩ := gaussian_curve10_ref_window ha hp he (Or.inr hr) (by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩)
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem gaussian_curve10_ref_window_reduced_iff (ha : 1 < α)
    (hr : log (curve10Limit (α-1)) ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := gaussian_curve10_ref_window_min ha hu he hr hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_curve10_ref_window_orbit_iff (ha : 1 < α)
    (hr : log (curve10Limit (α-1)) ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := gaussian_curve10_ref_window_min ha hp he hr hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_curve10_ref_window_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_curve10_ref_window_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

theorem gaussian_curve10_ref_window_box_iff :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ},
      1/70 < a-1 → m ≤ curve10Limit (a-1) → b < log m →
      Box8Case a b q w → (positiveMasses q).card ≤ 2) := by
  constructor
  · intro h m _ q w a b _ _ _ hc
    obtain ⟨hb,_,_,_,_,_,hs,_,_,_,hm⟩ := hc
    exact h (by linarith only [hb] : 1 < a) hs.law hs.level hm
  intro h m _ q a b ha hq he hm
  rcases gaussian_box8_finite ha hq he hm with ht|⟨l,hl,r,w,_,hc,hu⟩
  · exact ht
  letI : NeZero l := hl
  obtain ⟨_,_,hb,_,_⟩ := curve10_ref_box_bound hc hu
  have hw : l ≤ curve10Limit (a-1) ∧ b < log l := by
    obtain ⟨_,_,_,_,_,hf,hs,_,_,_,hm'⟩ := hc
    have hl' : l ≤ curve10Limit (a-1) := by
      by_contra! hbig
      rw [← support_all_iff.mp hf] at hbig
      have hloc : IsLocalMinOn gaussianWidth
          {z | Law z ∧ entropy a z = b ∧ positiveSupport z = positiveSupport r} r := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact isMinOn_iff.mp hm' z ⟨hz.1,hz.2.1⟩
      exact not_lt_of_ge (hs.curve10_ref_window_big ha hbig hloc).1 hu
    refine ⟨hl',?_⟩
    by_contra! hlarge
    have heq := (entropy_le_log_support hs.law ha)
    rw [hs.level,support_all_iff.mp hf] at heq
    have huni := (entropy_eq_log_support_iff hs.law ha).mp (by
      rw [hs.level,support_all_iff.mp hf]; exact heq.antisymm hlarge)
    have h1 : (positiveMasses r).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := mem_positiveMasses.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_positiveMasses.mp hy
      exact (huni i (mem_positiveSupport.mpr hi)).trans (huni j (mem_positiveSupport.mpr hj)).symm
    omega
  exact False.elim (not_lt_of_ge (h hb hw.1 hw.2 hc) hu)

end Selection
