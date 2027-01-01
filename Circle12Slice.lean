import Circle12Extract

noncomputable section
open Metric Finset
namespace Selection

def Circle12Regular (f : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ f (ball 0 41.5) ∧
  ∀ z ∈ sphere (0:ℂ) 41.5, ‖f z‖ ≤ 1698693120000

theorem circle12_zero : 11 ∈ circle12Idx := by decide +kernel

theorem circle12_slice {u : ℝ} (hu : |u| ≤ 1/2)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 41.5))
    (hb : ∀ z ∈ sphere (0:ℂ) 41.5, ‖f z‖ ≤ 1700000000000)
    {b : ℕ → ℝ} (ha : ∀ i ∈ circle12Idx, ‖f (circle12Pt i)‖ ≤ b i) :
    ‖f u‖ ≤ 0.00000014 + ∑ i ∈ circle12Idx, circle12w i * b i := by
  by_cases h : u = 0
  · have hm := single_le_sum (f := fun i => circle12w i * b i)
      (fun i hi => mul_nonneg (circle12_w_nonneg i) ((norm_nonneg _).trans (ha i hi)))
      circle12_zero
    have hz := ha 11 circle12_zero
    rw [circle12_center] at hz
    dsimp only at hm
    rw [show circle12w 11 = 1 by norm_num [circle12w,circle12W],one_mul] at hm
    rw [h,Complex.ofReal_zero]
    exact (hz.trans hm).trans (le_add_of_nonneg_left (by norm_num))
  have hu' : ‖(u:ℂ)‖ ≤ 1/2 := by simpa using hu
  have hn := circle12_distinguished hu' (by exact_mod_cast h)
  have hs : ∀ a ∈ insert (u:ℂ) circle12Grid, ‖a‖ ≤ 11 := by
    intro a ha'
    rcases mem_insert.mp ha' with rfl|hi
    · exact hu'.trans (by norm_num)
    · exact circle12_ball a hi
  have he := circle12_residue_bound (insert_nonempty _ _) (by norm_num)
    (by norm_num) hs hf hb
  rw [card_insert_of_not_mem hn,circle12_card] at he
  have hp := mul_le_mul (circle12_product hu) he (norm_nonneg _) (by positivity)
  change ‖circle12P u‖ * _ ≤ _ at hp
  rw [← norm_mul,circle12_identity hn] at hp
  let c := fun i => circle12P u * ((circle12Pt i-(u:ℂ))⁻¹ *
    Lagrange.nodalWeight circle12Grid id (circle12Pt i)) * f (circle12Pt i)
  have hd : ‖∑ i ∈ circle12Idx, c i‖ ≤ ∑ i ∈ circle12Idx, circle12w i * b i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    unfold c
    rw [norm_mul]
    exact mul_le_mul (circle12_w_bound hu hi) (ha i hi) (norm_nonneg _) (circle12_w_nonneg _)
  have he' : ‖f u + ∑ i ∈ circle12Idx, c i‖ ≤ 0.00000014 := by
    apply hp.trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 1593350922240000)) (by norm_num))
    norm_num
  have h' := norm_sub_le (f u + ∑ i ∈ circle12Idx, c i) (∑ i ∈ circle12Idx, c i)
  rw [add_sub_cancel_right] at h'
  exact h'.trans (add_le_add he' hd)

theorem circle12_shift {u : ℝ} (hu : |u| ≤ 1/2)
    {f : ℂ → ℂ} (hf : Circle12Regular f) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    {b : ℕ → ℝ} (ha : ∀ i ∈ circle12Idx, ‖f (circle12Pt i) - c‖ ≤ b i) :
    ‖f u - c‖ ≤ 0.00000014 + ∑ i ∈ circle12Idx, circle12w i * b i := by
  refine circle12_slice (f := fun z => f z - c) hu (hf.1.sub diffContOnCl_const) ?_ ha
  intro z hz
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  linarith only [hf.2 z hz,hc']

end Selection
