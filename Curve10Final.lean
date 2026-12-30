import Curve10FinalData
import Curve10FinalRegion

/-! Simultaneous reduction of the minimum problem under the single-power
test. The residual set is not asserted to be empty. -/
noncomputable section
open Real Set
namespace Selection

def Curve10FinalCase {n : ℕ} [NeZero n] (α h : ℝ) (u c : Fin n → ℝ) : Prop :=
  Box8Case α h u c ∧ 1/70 < α-1 ∧ n ≤ curve10Limit (α-1) ∧ h < log n ∧
  (positiveMasses u).card = 3 ∧ (1.1 ≤ α → α ≤ 1.25 → n = 3) ∧
  ∃ i j k, 0 < u j ∧ u j < u k ∧ u k < u i ∧
    (∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k) ∧ c i = 0 ∧
    Curve10Variation u c α i j k ∧ Curve10Region u c α i j k

theorem gaussian_curve10_final_iff (ht : Slide10Test) :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ}, ¬Curve10FinalCase a b q w) := by
  rw [gaussian_curve10_ref_window_box_iff]
  constructor
  · intro h m _ q w a b hc
    obtain ⟨hbox,hb,hn,he,h3,_⟩ := hc
    have h2 := h hb hn he hbox
    omega
  intro h m _ q w a b hb hn he hc
  by_contra! h3
  have hcopy := hc
  obtain ⟨_,_,h4,_,_,hf,hs,_,_,_,hm⟩ := hcopy
  have ha : 1 < a := by linarith only [hb]
  have hloc : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy a r = b ∧ positiveSupport r = positiveSupport q} q := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  have hshape := hs.full10_min_shape ha (hs.full10_window ht) hloc
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ := hshape.labels h3
  have hcard := hshape.1
  obtain ⟨htop,hvar⟩ := hs.curve10_final_variation ht ha hj hjk hki hmid hloc
  have hr := hs.curve10_final_region ht ha hb hj hjk hki hmid htop hloc
  have hwin (hl : 1.1 ≤ a) (hu : a ≤ 1.25) : m = 3 := by
    by_contra! hne
    have hs4 : 4 ≤ (positiveSupport q).card := by rw [support_all_iff.mp hf]; omega
    exact not_lt_of_ge (gaussian_curve10_final_mid_two ht hl hu hs.law hs.level (Or.inl hs4) hloc) h3
  exact h (q := q) (w := w) (a := a) (b := b)
    ⟨hc,hb,hn,he,by omega,hwin,i,j,k,hj,hjk,hki,hmid,htop,hvar,hr⟩

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_curve10_final_min_two (ht : Slide10Test)
    (hl : 1.1 ≤ α) (hu : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hn : 4 ≤ (positiveSupport p).card ∨ log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  have ha : 1 < α := by linarith only [hl]
  have hloc : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hloc
  have h2 := gaussian_curve10_final_mid_two ht hl hu hp he hn hloc
  exact ⟨h2,reg8_pattern ha hp he h2 (hs.full10_min_shape ha (hs.full10_window ht) hloc)⟩

theorem gaussian_curve10_final_min (ht : Slide10Test) (hl : 1.1 ≤ α) (hupp : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hr : log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  have ha : 1 < α := by linarith only [hl]
  obtain ⟨h2,hc⟩ := gaussian_curve10_final_min_two ht hl hupp hp he (Or.inr hr) hm
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem gaussian_curve10_final_reduced_iff (ht : Slide10Test) (hl : 1.1 ≤ α) (hupp : α ≤ 1.25)
    (hr : log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  have ha : 1 < α := by linarith only [hl]
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := gaussian_curve10_final_min ht hl hupp hu he hr hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_curve10_final_orbit_iff (ht : Slide10Test) (hl : 1.1 ≤ α) (hupp : α ≤ 1.25)
    (hr : log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := gaussian_curve10_final_min ht hl hupp hp he hr hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_curve10_final_reduced_iff ht hl hupp hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_curve10_final_reduced_iff ht hl hupp hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection
