import Slide10Reduction

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def whole10P (x C k : ℝ) (S : Set ℝ) : ℝ → ℝ :=
  S.indicator (fun t => C * gaussianPhi (t-x) ^ (k-1))

def whole10Power (x C k : ℝ) (S : Set ℝ) : ℝ → ℝ :=
  S.indicator (fun t => C * gaussianOmega t * gaussianPhi (t-x) ^ k)

theorem whole10_density (x C k : ℝ) (S : Set ℝ) (t : ℝ) :
    osc9Density x (whole10P x C k S) t = whole10Power x C k S t := by
  unfold osc9Density whole10P whole10Power
  by_cases h : t ∈ S
  · have he := Real.rpow_add (gaussianPhi_pos (t-x)) (k-1) 1
    rw [sub_add_cancel, Real.rpow_one] at he
    rw [indicator_of_mem h,indicator_of_mem h,he]
    ring
  rw [indicator_of_not_mem h,indicator_of_not_mem h,mul_zero]

theorem whole10_law {x C k : ℝ} {S : Set ℝ} (hx : 0 ≤ x) (hc : 0 < C)
    (hk : 1 ≤ k) (hs : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S)
    (hm : (∫ t, whole10Power x C k S t) = 1)
    (h5 : (∫ t, whole10Power x C k S t * millsL t) ≤ 5) :
    Cap10Law x (whole10P x C k S) := by
  have hn (t : ℝ) : 0 ≤ whole10P x C k S t := by
    unfold whole10P
    by_cases h : t ∈ S
    · rw [indicator_of_mem h]
      exact (mul_pos hc (Real.rpow_pos_of_pos (gaussianPhi_pos _) _)).le
    rw [indicator_of_not_mem h]
  refine ⟨hx,?_,hn,?_,?_,?_⟩
  · intro a b hab
    by_cases ha : a ∈ S
    · rw [whole10P,indicator_of_mem ha,indicator_of_mem (hs ha hab)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (gaussianPhi_pos _).le
        (gaussianPhi_mono (sub_le_sub_right hab x)) (sub_nonneg.mpr hk)) hc.le
    rw [whole10P,indicator_of_not_mem ha]
    exact hn b
  · rintro a b d hab hbd ⟨u,hua,hpu⟩
    have hu : u ∈ S := by
      by_contra h
      rw [whole10P,indicator_of_not_mem h] at hpu
      exact (lt_irrefl _) hpu
    have ha := hs hu hua.le
    have hb := hs ha hab.le
    have hv (t : ℝ) (h : t ∈ S) :
        log (whole10P x C k S t) = log C + (k-1)*osc9Z x t := by
      rw [whole10P,indicator_of_mem h,Real.log_mul hc.ne'
        (Real.rpow_pos_of_pos (gaussianPhi_pos _) _).ne',Real.log_rpow (gaussianPhi_pos _)]
      rfl
    rw [hv a ha,hv b hb,hv d (hs hb hbd.le)]
    exact le_of_eq (by ring)
  · simp only [whole10_density]
    exact hm
  simp only [cap10M,cap10Int,whole10_density]
  exact h5

def Whole10Powers : Prop :=
  ∃ ε > (0:ℝ), ∀ (x C k : ℝ) (S : Set ℝ), 0 ≤ x → 0 < C → 1 ≤ k →
    (∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S) →
    (∫ t, whole10Power x C k S t) = 1 →
    (∫ t, whole10Power x C k S t * millsL t) ≤ 5 →
    let E := fun g : ℝ → ℝ => ∫ t, whole10Power x C k S t * g t
    E wr9R + E millsL * E millsQ - 2 * (E millsQ)^2 / E millsL ≤ -ε

theorem whole10_all (ht : Slide10Test) : Whole10Powers := by
  obtain ⟨ε,hε,he⟩ := slide10_uniform_iff.mp ht
  refine ⟨ε,hε,?_⟩
  intro x C k S hx hc hk hs hm h5
  have hv := he _ _ (whole10_law hx hc hk hs hm h5)
  simp only [cap10D,cap10M,cap10Int,whole10_density] at hv
  exact hv

end Selection
