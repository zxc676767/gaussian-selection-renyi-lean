import Act9Diff
import Act9Pair

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a H : ℝ → ℝ} {m q r : ℝ}

def act9Cost (μ : Measure ℝ) (a H : ℝ → ℝ) (K : ℝ) :=
  var9Cost (act9Moment μ a H K millsL) (act9Moment μ a H K millsQ) (act9Moment μ a H K wr9R) 0

theorem act9_opt (hi : Act9Finite μ) (ha : Pg9 a) (hn : ∀ t, 0 ≤ a t)
    (hh : Pg9 H) (hm : 0 < m) (hu : m ≤ 5)
    (he : ∫ t, millsL t ∂μ = m) (hg : ∫ t, millsQ t ∂μ = q) (hr : ∫ t, wr9R t ∂μ = r)
    {K : ℝ} (hk : act9A μ m a-K*act9A μ m H < 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), act9Moment μ a H K millsL s ≤ 5 →
      act9Cost μ a H K s ≤ osc9D m q r) :
    0 ≤ act9B μ m q r a-K*act9B μ m q r H := by
  let u := fun t => a t-K*H t
  have iu := ha.sub ((Pg9.cn K).mul hh)
  have hd {g : ℝ → ℝ} (hj : Pg9 g) :=
    act9_diff ha.1 hn hh.1 hj.1 (hi ha) (hi hh) (hi hj)
      (hi (hh.mul ha)) (hi (hj.mul ha)) (hi (hj.mul hh)) (hi ((hj.mul hh).mul ha)) K
  have dl := hd pg9_L
  have dq := hd pg9_Q
  have dr := hd pg9_R
  rw [he] at dl
  rw [hg] at dq
  rw [hr] at dr
  have h0 : act9Moment μ a H K millsL 0 = m := (act9_zero _ _ _ _ _).trans he
  have hq0 := (act9_zero μ a H K millsQ).trans hg
  have hd' : HasDerivAt (act9Cost μ a H K) (-(act9B μ m q r u)) 0 := by
    unfold act9B act9Pair u
    rw [var9_integrate (hi iu) (hi (pg9_L.mul iu)) (hi (pg9_Q.mul iu)) (hi (pg9_R.mul iu))]
    exact var9_cost_deriv hm h0 hq0 dl dq dr 0
  have hF : act9Cost μ a H K 0 = osc9D m q r := by
    simp only [act9Cost,var9Cost,act9_zero,he,hg,hr,zero_mul,sub_zero]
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
