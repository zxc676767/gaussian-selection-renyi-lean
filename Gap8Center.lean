import Gap8Stein
import Gap8Value

/-! Center-of-mass displacement from one or more certificates. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {x z : ℝ}

theorem Gap8Bound.value {f : ℝ → ℝ} {a : ℝ} (hb : Gap8Bound p v x f)
    (hp : Law p) (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hv : Gap8Value p v x f a) : a ≤ 0 :=
  hv.2.symm.trans_le (hb.integral hp ht hx hv.1)

theorem gap8_distance (hp : Law p) (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    {k : ℝ} (hk : 0 ≤ k) (hf : Gap8Bound p v x (fun t => k*(millsL t-millsL z)^2-1)) :
    k*(gaussianM p v x-millsL z)^2 ≤ 1 := by
  let d := gaussianM p v x-millsL z
  have he := ((gap8_value_ell hp v x).scale (2*k*d)).add
    (gap8_value hp v x (-k*d^2-2*k*d*millsL z-1))
  have hb : Gap8Bound p v x (fun t => (2*k*d)*millsL t+(-k*d^2-2*k*d*millsL z-1)) := by
    apply hf.mono
    intro t
    linarith only [mul_nonneg hk (sq_nonneg (millsL t-millsL z-d))]
  have h := hb.value hp ht hx he
  unfold d at h
  linarith only [h]

theorem gap8_center_growth (z : ℝ) :
    Gap8Growth (fun t => millsL t-millsL z) := by
  simp only [sub_eq_add_neg]
  exact gap8_ell.add (gap8_const _)

theorem gap8_v_cont : Continuous millsV :=
  continuous_iff_continuousAt.mpr fun t => (millsV_deriv t).continuousAt

theorem gap8_l_cont : Continuous millsL :=
  continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt

theorem gap8_q_bound (p v : Fin n → ℝ) (x : ℝ) :
    Gap8Bound p v x (fun t => (2*millsL t*millsV t-gaussianOmega t*millsQ t) -
      millsQ t*(millsL t-gaussianReverseSum p v (t-x))) := by
  refine ⟨millsQ,fun t => (2*millsL t*millsV t-gaussianOmega t*millsQ t),
    gap8_q,?_,?_,fun _ => le_rfl⟩
  · have hw := continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
    have hq : Continuous millsQ := (gap8_l_cont.pow 2).sub gap8_v_cont
    exact ((continuous_const.mul gap8_l_cont).mul gap8_v_cont).sub (hw.mul hq)
  intro t
  convert ((millsL_deriv t).pow 2).sub (millsV_deriv t) using 1
  norm_num

end Selection
