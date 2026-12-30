import Curve10RefTight
import Curve10RefFull

/-! Score ten and its consequences for local and global minimizers. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h : ℝ}

theorem curve10_ref_ten : 1+(rankN 10:ℝ) < exp 53.5 := by
  have h := curve10_ref_rank_ceiling (by norm_num : (0:ℝ) ≤ 100) (by norm_num)
  have hs : √(100:ℝ) = 10 := by
    rw [show (100:ℝ) = (10:ℝ)^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
  rw [hs,show (100:ℝ)/2+3.5=53.5 by norm_num] at h
  exact h

theorem PriceSolution.curve10_ref_ten_end (hs : PriceSolution α h p v)
    (ha : 1 < α) (hb : 1/37 ≤ α-1)
    (hr : 53.5 ≤ h ∨ 1 + rankN 10 < (positiveSupport p).card)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    smallEnd p := by
  by_contra hf
  have hn := hs.curve10_ref_min_exception ha hb hm hf
  have hh := hr.resolve_right (not_lt.mpr hn)
  have hl := entropy_support_lower_bound hs.law ha
  rw [hs.level] at hl
  have ht := Nat.ceil_le.mp (hl.trans hn)
  rw [Nat.cast_add,Nat.cast_one] at ht
  exact (not_lt.mpr (exp_le_exp.mpr hh)) (ht.trans_lt curve10_ref_ten)

theorem gaussian_curve10_ref_ten_face (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : 53.5 ≤ h ∨ 1 + rankN 10 < (positiveSupport p).card)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 2 := by
  rcases le_total (α-1) (1/37) with hb|hb
  · apply gaussian_curve10_ref_face_low ha hp he hb _ hm
    rcases hr with hh|hn
    · exact Or.inr (by linarith only [hh])
    have hle := curve10_ref_rank_mono (show √77.7 ≤ (10:ℝ) from
      sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    exact Or.inl (lt_of_le_of_lt (Nat.add_le_add_left hle _) hn)
  obtain ⟨w,hs⟩ := curve10_face_solution ha hp he hm
  exact (smallEnd_no_repeat (hs.curve10_ref_ten_end ha hb hr hm)).1

theorem gaussian_curve10_ref_ten_two (ha : 1 < α) (hh : 53.5 ≤ h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  apply gaussian_curve10_ref_ten_face ha hp he (Or.inl hh)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_curve10_ref_ten_shape (ha : 1 < α) (hb : 1/37 ≤ α-1) (hh : 53.5 ≤ h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    smallEnd p := by
  obtain ⟨w,hs⟩ := min_solution ha hp he hm
  apply hs.curve10_ref_ten_end ha hb (Or.inl hh)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_curve10_ref_ten_iff (ha : 1 < α) (hb : 1/37 ≤ α-1) (hh : 53.5 ≤ h)
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨gaussian_curve10_ref_ten_shape ha hb hh hp he,fun hs => ?_⟩
  have he' := (entropy_attainable_iff (NeZero.pos n) ha h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hc⟩ := gaussianWidth_extrema ha he'
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hc r hr.1 hr.2).1
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨h3,ht⟩ := smallEnd_no_repeat (gaussian_curve10_ref_ten_shape ha hb hh hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit ha hp he h2 hr hq eq h3 ht
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

theorem gaussian_curve10_ref_ten_P (ha : 1 < α) (hb : 1/37 ≤ α-1) (hbound : 53.5 ≤ h) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ := by
  have hα := ha
  obtain ⟨P,hP,hE,hs,ht,ho⟩ := smallEnd_orbit (NeZero.pos n) hα hh
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨hN,hL⟩ := min_left_label hα hP hE h2 hr
  have hm := (gaussian_curve10_ref_ten_iff ha hb hbound hP hE).mpr hs
  refine ⟨P,hP,hE,ht,hN,hL,hm,?_⟩
  intro q
  constructor
  · rintro ⟨hq,he,hmin⟩
    exact ho q hq he (gaussian_curve10_ref_ten_shape ha hb hbound hq he hmin)
  rintro ⟨σ,rfl⟩
  exact ⟨law_permute hP σ,(entropy_permute α P σ).trans hE,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm P σ).trans_le (isMinOn_iff.mp hm r h)⟩

/-- Exhaustive reduction of the unrestricted two-mass claim to
a bounded full-support case, retaining the order-dependent cutoff. -/
theorem gaussian_curve10_ref_ten_box_iff :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ},
      m ≤ 1 + rankN 10 → m ≤ 1 + rankN (gap9Radius (a-1)) → 1/70 < a-1 → b < 53.5 →
      (a-1 ≤ 1/37 → m ≤ 1 + rankN (√77.7) ∧ b < 42.35) →
      Box8Case a b q w → (positiveMasses q).card ≤ 2) := by
  constructor
  · intro h m _ q w a b _ _ _ _ _ hc
    obtain ⟨hb,_,_,_,_,_,hs,_,_,_,hm⟩ := hc
    exact h (by linarith only [hb] : 1 < a) hs.law hs.level hm
  intro h m _ q a b ha hq he hm
  rcases gaussian_box8_finite ha hq he hm with ht|⟨l,hl,r,w,_,hc,hu⟩
  · exact ht
  letI : NeZero l := hl
  obtain ⟨hn,_,hb,_,h37⟩ := curve10_ref_box_bound hc hu
  have hh : l ≤ 1 + rankN 10 ∧ b < 53.5 := by
    obtain ⟨_,_,_,_,_,hf,hs,_,_,_,hm'⟩ := hc
    by_contra hbad
    have hcase : 53.5 ≤ b ∨ 1 + rankN 10 < (positiveSupport r).card := by
      rw [support_all_iff.mp hf]
      by_cases hl' : l ≤ 1 + rankN 10
      · exact Or.inl (le_of_not_gt fun hlt => hbad ⟨hl',hlt⟩)
      exact Or.inr (lt_of_not_ge hl')
    refine not_lt_of_ge (gaussian_curve10_ref_ten_face ha hs.law hs.level hcase ?_) hu
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm' q ⟨hq.1,hq.2.1⟩
  exact False.elim (not_lt_of_ge (h hh.1 hn hb hh.2 h37 hc) hu)

end Selection
