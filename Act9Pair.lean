import Pg9Variation
import Var9Cost

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

def act9Pair (μ : Measure ℝ) (f a : ℝ → ℝ) := ∫ t, f t*a t ∂μ

def act9A (μ : Measure ℝ) (m : ℝ) (a : ℝ → ℝ) := act9Pair μ (fun t => m-millsL t) a
def act9B (μ : Measure ℝ) (m q r : ℝ) (a : ℝ → ℝ) :=
  act9Pair μ (osc9Variation m q (osc9D m q r) 0) a

def Act9Finite (μ : Measure ℝ) : Prop := ∀ ⦃f⦄, Pg9 f → Integrable f μ

theorem act9_finite {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t) : Act9Finite (osc9Measure x p) :=
  fun _ hf => Pg9.integral hx hp hn hb hf

variable {μ : Measure ℝ} {a H f : ℝ → ℝ}

theorem act9_pair (h : Act9Finite μ) (hf : Pg9 f) (ha : Pg9 a) (hh : Pg9 H) (K : ℝ) :
    act9Pair μ f (fun t => a t-K*H t) = act9Pair μ f a - K*act9Pair μ f H := by
  have he t : f t * (a t-K*H t) = f t*a t-K*(f t*H t) := by ring
  simp only [act9Pair,he]
  rw [integral_sub (h (hf.mul ha)) ((h (hf.mul hh)).const_mul K),integral_mul_left]

theorem act9_a_sum (h : Act9Finite μ) (ha : Pg9 a) (m : ℝ) :
    act9A μ m a = m*(∫ t, a t ∂μ) - ∫ t, millsL t*a t ∂μ := by
  simp only [act9A,act9Pair,sub_mul]
  rw [integral_sub ((h ha).const_mul _) (h (pg9_L.mul ha)),integral_mul_left]

theorem act9_variation (h : Act9Finite μ) (ha : Pg9 a) (m q r l : ℝ) :
    act9Pair μ (osc9Variation m q (osc9D m q r) l) a =
      act9B μ m q r a + l*act9A μ m a := by
  have he t : osc9Variation m q (osc9D m q r) l t * a t =
      osc9Variation m q (osc9D m q r) 0 t * a t + l*((m-millsL t)*a t) := by
    unfold osc9Variation tail9Variation
    ring
  simp only [act9B,act9A,act9Pair,he]
  rw [integral_add (h ((pg9_F _ _ _ _).mul ha))
    ((h (((Pg9.cn m).sub pg9_L).mul ha)).const_mul l),integral_mul_left]

theorem act9_weight {u v U V : ℝ} (hu : 0 ≤ u) (hU : 0 < U)
    (h : ∀ K : ℝ, 0 ≤ K → u-K*U < 0 → 0 ≤ v-K*V) :
    0 ≤ v+(-V/U)*u := by
  have hf : Continuous (fun K : ℝ => v-K*V) := continuous_const.sub (continuous_id.mul continuous_const)
  have hh : 0 ≤ v-(u/U)*V := by
    by_contra! hn
    obtain ⟨K,hk,hk'⟩ := ((hf.continuousAt.eventually (gt_mem_nhds hn)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (u/U))) |>.and self_mem_nhdsWithin).exists
    have ht : u/U < K := hk'
    exact (not_lt_of_ge (h K ((div_nonneg hu hU.le).trans ht.le)
      (sub_neg.mpr ((div_lt_iff₀ hU).mp ht)))) hk
  convert hh using 1
  ring

theorem act9_feasible_deriv {M F : ℝ → ℝ} {u v : ℝ} (hm : M 0 ≤ 5)
    (hd : HasDerivAt M u 0) (hf : HasDerivAt F (-v) 0) (hu : u < 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), M s ≤ 5 → F s ≤ F 0) : 0 ≤ v := by
  apply neg_nonpos.mp
  apply var9_right_nonpos hf
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hu),h,
    self_mem_nhdsWithin] with s hs hh ht
  rw [smul_eq_mul,zero_add] at hs
  exact hh ((sub_neg.mp (neg_of_mul_neg_right hs (inv_nonneg.mpr (mem_Ioi.mp ht).le))).le.trans hm)

end Selection
