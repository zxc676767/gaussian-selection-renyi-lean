import VariationRate
import Mathlib.Tactic.Positivity

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

def velocityNear (f : ℝ → ℝ) (x : ℝ) :=
  ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 x, HasDerivAt f (d t) t) ∧ ContinuousAt d x

variable {f g : ℝ → ℝ} {x α : ℝ}

theorem velocityNear.cont (hf : velocityNear f x) : ContinuousAt f x := by
  obtain ⟨_,h,_⟩ := hf
  exact h.self_of_nhds.continuousAt

theorem velocityNear.linear (b k : ℝ) : velocityNear (fun t => b+t*k) x := by
  refine ⟨fun _ => k,Eventually.of_forall fun t => ?_,continuousAt_const⟩
  simpa using ((hasDerivAt_id' t).mul_const k).const_add b

theorem velocityNear.sub (hf : velocityNear f x) (hg : velocityNear g x) :
    velocityNear (fun t => f t - g t) x := by
  obtain ⟨d,hd,cd⟩ := hf
  obtain ⟨e,he,ce⟩ := hg
  exact ⟨fun t => d t-e t, (hd.and he).mono fun _ h => h.1.sub h.2, cd.sub ce⟩

theorem velocityNear.mul (hf : velocityNear f x) (hg : velocityNear g x) :
    velocityNear (fun t => f t * g t) x := by
  have h := hf.cont
  have k := hg.cont
  obtain ⟨d,hd,cd⟩ := hf
  obtain ⟨e,he,ce⟩ := hg
  exact ⟨fun t => d t*g t+f t*e t, (hd.and he).mono fun _ u => u.1.mul u.2,
    (cd.mul k).add (h.mul ce)⟩

theorem velocityNear.div (hf : velocityNear f x) (hg : velocityNear g x) (hn : g x ≠ 0) :
    velocityNear (fun t => f t / g t) x := by
  have h := hf.cont
  have k := hg.cont
  obtain ⟨d,hd,cd⟩ := hf
  obtain ⟨e,he,ce⟩ := hg
  refine ⟨fun t => (d t*g t-f t*e t)/(g t)^2, ?_,
    ((cd.mul k).sub (h.mul ce)).div (k.pow 2) (pow_ne_zero _ hn)⟩
  filter_upwards [hd,he,k.eventually_ne hn] with t ht hu hv
  exact ht.div hu hv

theorem velocityNear.pow (hf : velocityNear f x) (ha : 1 < α) :
    velocityNear (fun t => (f t)^α) x := by
  have h := hf.cont
  obtain ⟨d,hd,cd⟩ := hf
  refine ⟨fun t => d t * α * (f t)^(α-1), hd.mono fun _ ht =>
    ht.rpow_const (Or.inr ha.le), ?_⟩
  exact (cd.mul continuousAt_const).mul
    (((Real.continuous_rpow_const (sub_nonneg.mpr ha.le)).continuousAt).comp h)

theorem velocityNear.comp (hf : velocityNear f (g x)) (hg : velocityNear g x) :
    velocityNear (fun t => f (g t)) x := by
  have k := hg.cont
  obtain ⟨d,hd,cd⟩ := hf
  obtain ⟨e,he,ce⟩ := hg
  refine ⟨fun t => d (g t)*e t, ?_, (cd.comp k).mul ce⟩
  filter_upwards [k.eventually hd,he] with t ht hu
  exact ht.comp t hu

def pairPow (α s : ℝ) := s^α+(1-s)^α
def pairRate (α s : ℝ) := α*s^(α-1)-α*(1-s)^(α-1)

theorem pairPow_deriv (ha : 1 < α) (s : ℝ) : HasDerivAt (pairPow α) (pairRate α s) s := by
  convert (Real.hasDerivAt_rpow_const (x := s) (Or.inr ha.le)).add
    (((hasDerivAt_id' s).const_sub 1).rpow_const (Or.inr ha.le)) using 1
  unfold pairRate
  ring

theorem pairRate_cont (ha : 1 < α) : Continuous (pairRate α) := by
  have h := Real.continuous_rpow_const (sub_nonneg.mpr ha.le)
  exact (continuous_const.mul h).sub (continuous_const.mul (h.comp (continuous_const.sub continuous_id)))

theorem pairRate_ne (ha : 1 < α) {s : ℝ} (hs : 0 < s) (ht : s < 1) (he : s ≠ 1-s) :
    pairRate α s ≠ 0 := by
  intro h
  have hh := mul_left_cancel₀ (by linarith : α ≠ 0) (sub_eq_zero.mp h)
  exact he ((Real.rpow_left_inj hs.le (sub_nonneg.mpr ht.le) (by linarith : α-1 ≠ 0)).mp hh)

end Selection
