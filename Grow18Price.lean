import Seed18Near
import MaxFaceBox

/-! A second-order estimate for increasing one of the active prices. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {i : Fin n} {r : Fin n → Fin n}

def grow18B (r : Fin n → Fin n) (c : Fin n → ℝ) : ℝ :=
  faceB (gaussianSpace n) (fun i x => x i) r c

theorem grow18_price (hr : Active p r) (c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    grow18B r (bump c i t) ≤ grow18B r c +
      t * pickMass (gaussianSpace n) (rule p (fun j x => x j) (bump c i t)) i := by
  let d := bump c i t
  let J := rule p (fun j (x : Fin n → ℝ) => x j) d
  let s := {x | J x = i}
  have hs : MeasurableSet s := pickFiber (rule_measurable (fun i => measurable_pi_apply i) p d) i
  have hf : Integrable (s.indicator (1 : (Fin n → ℝ) → ℝ)) (gaussianSpace n) :=
    (integrable_const (1:ℝ)).indicator hs
  have he : pickMass (gaussianSpace n) J i =
      ∫ x, s.indicator (1 : (Fin n → ℝ) → ℝ) x ∂gaussianSpace n := by
    rw [integral_indicator_one hs]
    rfl
  have hi := (canonical_scores n).1
  change grow18B r d ≤ grow18B r c + t * pickMass _ J i
  unfold grow18B faceB surplus
  rw [he,←integral_mul_left,←integral_add (faceB_int hi r c) (hf.const_mul t)]
  apply integral_mono_ae (faceB_int hi r d) ((faceB_int hi r c).add (hf.const_mul t))
  filter_upwards [rule_wins (canonical_scores n).2.2 hr d] with x hx
  have hh : x (J x) + c (J x) ≤ topValue (fun j => x (r j) + c (r j)) := by
    have h := le_topValue (fun j => x (r j) + c (r j)) (J x)
    rw [hr.2 (J x) hx.1] at h
    exact h
  change topValue (fun j => x (r j) + d (r j)) ≤
    topValue (fun j => x (r j) + c (r j)) + t * s.indicator (1 : (Fin n → ℝ) → ℝ) x
  rw [hx.top hr]
  change x (J x) + bump c i t (J x) ≤ _
  rw [bump,←add_assoc]
  refine add_le_add hh ?_
  by_cases ht : J x = i <;> simp [s,ht]

theorem grow18_mass (hp : Law p) (hi : 0 < p i) (c : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    pickMass (gaussianSpace n) (rule p (fun j x => x j) (bump c i t)) i ≤
      gaussianJ p c (c i+t) := by
  rw [pickMass_gaussianJ hi,show bump c i t i = c i + t by simp [bump]]
  apply integral_mono (gaussianJ_kernel_integrable hp (bump c i t) _)
    (gaussianJ_kernel_integrable hp c _)
  intro z
  apply mul_le_mul_of_nonneg_right _ (gaussianOmega_pos _).le
  apply Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
  intro j _
  apply gaussianPhi_mono
  apply sub_le_sub_left
  unfold bump
  split_ifs <;> linarith

theorem grow18_quadratic (hp : Law p) (hi : 0 < p i) (hr : Active p r)
    (hm : pickMass (gaussianSpace n) (rule p (fun j x => x j) c) = p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      grow18B r (bump c i t) ≤ grow18B r c + t*p i + M*t^2 := by
  let f := gaussianJ p c
  let a := c i
  let M := max 1 (deriv f a + 1)
  have h : HasDerivAt (fun t => f (a+t)) (deriv f a) 0 := by
    simpa only [add_zero,mul_one] using
      (((gaussianJ_differentiable hp c) (a+0)).hasDerivAt.comp (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).const_add a))
  have hM : deriv f a < M := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hlim := ((hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsGT_le_nhdsNE 0)).eventually (Iio_mem_nhds hM)
  refine ⟨M,le_max_left _ _,?_⟩
  filter_upwards [hlim,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  rw [slope_def_field,sub_zero,add_zero] at ht
  have ht'' := (div_lt_iff₀ ht').mp ht
  have hpm := (grow18_mass hp hi c ht'.le).trans (sub_lt_iff_lt_add.mp ht'').le
  change pickMass _ _ i ≤ M*t + gaussianJ p c (c i) at hpm
  rw [←calibrated_gaussianJ hm i hi] at hpm
  exact (grow18_price hr c i t).trans
    (by linarith only [mul_le_mul_of_nonneg_left hpm ht'.le])

end Selection
