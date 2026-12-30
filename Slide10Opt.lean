import Slide10Diff
import Act9Pair

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m q r : ℝ}

def slide10Cost (μ : Measure ℝ) (x k K : ℝ) :=
  var9Cost (slide10Moment μ x k K millsL) (slide10Moment μ x k K millsQ)
    (slide10Moment μ x k K wr9R) 0

theorem slide10_opt (hi : Act9Finite μ) {x k K : ℝ} (h0k : 0 ≤ k) (hK : 0 ≤ K)
    (hm : 0 < m) (hu : m ≤ 5)
    (he : ∫ t, millsL t ∂μ = m) (hg : ∫ t, millsQ t ∂μ = q) (hr : ∫ t, wr9R t ∂μ = r)
    (hk : act9A μ m (fun t => k*slide10W x t)-K*act9A μ m (slide10H x) < 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), slide10Moment μ x k K millsL s ≤ 5 →
      slide10Cost μ x k K s ≤ osc9D m q r) :
    0 ≤ act9B μ m q r (fun t => k*slide10W x t)-K*act9B μ m q r (slide10H x) := by
  let a := fun t => k*slide10W x t
  let H := slide10H x
  have ha : Pg9 a := (Pg9.cn k).mul (pg9_shift x)
  have hh : Pg9 H := slide10_h x
  let u := fun t => a t-K*H t
  have iu := ha.sub ((Pg9.cn K).mul hh)
  have hd {g : ℝ → ℝ} (hj : Pg9 g) := slide10_diff hi x h0k hK hj
  have dl := hd pg9_L
  have dq := hd pg9_Q
  have dr := hd pg9_R
  rw [he] at dl
  rw [hg] at dq
  rw [hr] at dr
  have h0 : slide10Moment μ x k K millsL 0 = m := (slide10_start (μ := μ) x k K _).trans he
  have hq0 := (slide10_start (μ := μ) x k K millsQ).trans hg
  have hd' : HasDerivAt (slide10Cost μ x k K) (-(act9B μ m q r u)) 0 := by
    unfold act9B act9Pair u
    rw [var9_integrate (hi iu) (hi (pg9_L.mul iu)) (hi (pg9_Q.mul iu)) (hi (pg9_R.mul iu))]
    exact var9_cost_deriv hm h0 hq0 dl dq dr 0
  have hF : slide10Cost μ x k K 0 = osc9D m q r := by
    simp only [slide10Cost,var9Cost,slide10_start,he,hg,hr,zero_mul,sub_zero]
  have hM : act9A μ m u < 0 := by
    unfold act9A u
    rw [act9_pair hi ((Pg9.cn m).sub pg9_L) ha hh K]
    exact hk
  unfold u at hM
  rw [act9_a_sum hi iu] at hM
  have hb := act9_feasible_deriv (h0.trans_le hu) dl hd' hM (by rwa [hF])
  unfold act9B u at hb
  rw [act9_pair hi (pg9_F _ _ _ _) ha hh K] at hb
  exact hb

end Selection
