import Run18StarDecayResult

/-! The overlap error is negligible in the exact scaling of the
limiting objective, even with an extra fixed polynomial weight. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_sqrt (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))⁻¹) F (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (centerlaw18_escape hb)).sqrt
  simpa only [Function.comp_apply,Real.sqrt_inv,Real.sqrt_zero] using h

theorem tailcorr18_convert (hx : 0 < x) (d s : ℝ) (q : ℕ) :
    x^(q+2)*d/s * (√x)⁻¹ = x^q * ((√x)^3 * (d/s)) := by
  have hs : 0 < √x := sqrt_pos.mpr hx
  have hh : x^2 * (√x)⁻¹ = (√x)^3 := by
    rw [←div_eq_mul_inv,div_eq_iff hs.ne',←pow_succ,show (3:ℕ)+1=2*2 by decide,
      pow_mul,sq_sqrt hx.le]
  rw [pow_add,←hh]
  ring

theorem tailcorr18_overlap {c : ℝ} [∀ i, NeZero (N i)]
    {Q : ∀ i, Fin (N i) → ℝ} {L : ∀ i, Fin (N i)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i * log (N i)) F (𝓝 c))
    (hc : c < horizon18Z/6) (q : ℕ)
    (hv : ∀ᶠ i in F, Law (Q i) ∧ entropy (1+b i) (Q i) = f i ∧
      ∀ k, Q i k ≤ Q i (L i)) :
    Tendsto (fun i => (centerlaw18K (b i))^q * ((√(centerlaw18K (b i)))^3 *
      ((star18Cost (Q i) (L i) - gaussianWidth (Q i)) / centerlaw18R (b i)))) F (𝓝 0) := by
  have ht := (star18_normalized hp hb hm hl hc (q+2) hv).mul (tailcorr18_sqrt hb)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi
  exact tailcorr18_convert hi _ _ q

end Selection
