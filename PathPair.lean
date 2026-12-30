import PathScalar
import PathInverse

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem pair_rescale {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (α : ℝ) :
    pairPow α (x/(x+y)) = (x^α+y^α)/(x+y)^α := by
  have h : 1-x/(x+y) = y/(x+y) := by field_simp
  rw [pairPow,h,Real.div_rpow hx.le (by positivity),Real.div_rpow hy.le (by positivity),add_div]

theorem pair_unscale {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : v < 1) (α : ℝ) :
    (u*v)^α+(u-u*v)^α = u^α * pairPow α v := by
  rw [show u-u*v = u*(1-v) by ring, Real.mul_rpow hu.le hv.le,
    Real.mul_rpow hu.le (sub_pos.mpr hw).le,pairPow,mul_add]

theorem path_solve {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) (ha : 1 < α)
    {f : ℝ → ℝ} (hf : velocityNear f 0) (h0 : f 0 = x^α + y^α) (D : ℝ) :
    ∃ a b : ℝ → ℝ, a 0 = x ∧ b 0 = y ∧ velocityNear a 0 ∧ velocityNear b 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), a t + b t = x+y+t*D ∧ (a t)^α+(b t)^α = f t := by
  let m := fun t : ℝ => x+y+t*D
  let s := x/(x+y)
  let q := fun t => f t/(m t)^α
  have hm : velocityNear m 0 := velocityNear.linear _ _
  have hm0 : m 0 = x+y := by simp [m]
  have hpos : 0 < m 0 := by rw [hm0]; positivity
  have hq : velocityNear q 0 := hf.div (hm.pow ha) (Real.rpow_pos_of_pos hpos α).ne'
  have he : q 0 = pairPow α s := by unfold s;rw [pair_rescale hx hy]; simp [q,h0,hm0]
  have hs : 0 < s := div_pos hx (add_pos hx hy)
  have ht : s < 1 := (div_lt_one (add_pos hx hy)).mpr (by linarith)
  have hn : s ≠ 1-s := by
    intro e
    have he' : 1-s = y/(x+y) := by unfold s; field_simp
    exact hne ((div_left_inj' (add_pos hx hy).ne').mp (e.trans he'))
  obtain ⟨g,e,hg,hd,hc,_⟩ := path_inverse
    (Eventually.of_forall (pairPow_deriv ha)) (pairRate_cont ha).continuousAt
    (pairRate_ne ha hs ht hn)
  rw [← he] at hg hd hc
  have hG : velocityNear g (q 0) := ⟨e,hd.mono (fun _ h => h.2),hc⟩
  let r := fun t => g (q t)
  have hr : velocityNear r 0 := hG.comp hq
  have hr0 : r 0 = s := hg
  have hmul : m 0*r 0 = x := by rw [hm0,hr0];exact mul_div_cancel₀ _ (add_pos hx hy).ne'
  refine ⟨fun t => m t*r t,fun t => m t-m t*r t,hmul,?_,hm.mul hr,hm.sub (hm.mul hr),?_⟩
  · dsimp only
    rw [hmul,hm0]
    ring
  filter_upwards [hq.cont.eventually hd, hm.cont.eventually (lt_mem_nhds hpos),
    hr.cont.eventually (lt_mem_nhds (hs.trans_eq hr0.symm)),
    hr.cont.eventually (gt_mem_nhds (hr0.trans_lt ht))] with t h h1 h2 h3
  refine ⟨by dsimp [m]; ring,?_⟩
  rw [pair_unscale (show 0 < m t from h1) (show 0 < r t from h2) (show r t < 1 from h3),
    show pairPow α (r t) = q t from h.1]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos h1 α).ne'

end Selection
