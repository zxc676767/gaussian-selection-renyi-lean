import Run18WinningLimit

/-! Conversion from Gaussian distance to a small positive scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {x d b : ι → ℝ} {v c : ℝ}

theorem winning18_escape (hb : Tendsto b F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < b i)
    (hc : 0 < c) (he : ∀ᶠ i in F, c ≤ b i * x i) : Tendsto x F atTop := by
  have ht : Tendsto b F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hb,hp⟩
  have hu := (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hu
  filter_upwards [hp,he] with i hi h
  rw [Function.comp_apply,← div_eq_mul_inv,div_le_iff₀ hi,mul_comm]
  exact h

theorem winning18_rate (j m : ℕ) (hb : Tendsto b F (𝓝 0))
    (hp : ∀ᶠ i in F, 0 < b i) (hc : 0 < c)
    (hx : Tendsto (fun i => b i*x i) F (𝓝 c)) (hd : Tendsto d F (𝓝 v))
    (hd' : ∀ᶠ i in F, 0 ≤ d i) :
    Tendsto (fun i => (b i)^2 * log (winning18V j m (d i) (x i))) F
      (𝓝 (-(winning18C ((j:ℝ)+1))*c^2)) := by
  have hg := winning18_escape (x := x) hb hp (half_pos hc)
    (hx.eventually (le_mem_nhds (half_lt_self hc)))
  have h := (winning18_limit j m hg hd hd').neg.mul (hx.pow 2)
  refine h.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  rw [mul_pow,neg_div,neg_neg,mul_comm ((b i)^2),← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne'),mul_comm]

end Selection
