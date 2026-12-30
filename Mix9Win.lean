import Var9Admissible
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace Selection

def mix9Moment (μ : Measure ℝ) (x : ℝ) (W g : ℝ → ℝ) :=
  (∫ t, g t*W (osc9Z x t) ∂μ) / (∫ t, W (osc9Z x t) ∂μ)

def Mix9Win (μ : Measure ℝ) (x : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (m q r : ℝ) : Prop :=
  ∀ W : ℝ → ℝ, Pg9 (fun t => W (osc9Z x t)) → (∀ z ∈ S, 0 < W z) →
    ConcaveOn ℝ S (fun z => f z+log (W z)) → MonotoneOn (fun z => f z+log (W z)) S →
    mix9Moment μ x W millsL ≤ 5 →
    osc9D (mix9Moment μ x W millsL) (mix9Moment μ x W millsQ) (mix9Moment μ x W wr9R)
      ≤ osc9D m q r

variable {μ : Measure ℝ} {x m q r : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

theorem Mix9Win.test (h : Mix9Win μ x S f m q r)
    {W a : ℝ → ℝ} {s : ℝ} (hp : Pg9 (fun t => W (osc9Z x t)))
    (hw : ∀ z ∈ S, 0 < W z)
    (hc : ConcaveOn ℝ S (fun z => f z+log (W z)))
    (hm : MonotoneOn (fun z => f z+log (W z)) S)
    (he : ∀ t, W (osc9Z x t) = var9Weight (a t) s)
    (hu : var9Moment μ a millsL s ≤ 5) : var9Path μ a 0 s ≤ osc9D m q r := by
  have h1 (g : ℝ → ℝ) : mix9Moment μ x W g = var9Moment μ a g s := by
    simp only [mix9Moment,var9Moment,var9Raw,he,one_mul]
  have hh := h W hp hw hc hm ((h1 _).trans_le hu)
  simpa only [h1,var9Path,var9Cost,zero_mul,sub_zero] using hh

theorem Mix9Win.forward (h : Mix9Win μ x S f m q r)
    (hf : ConcaveOn ℝ S f) (hg : MonotoneOn f S) : Var9Local μ x m q r := by
  intro t
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h0 : 0 ≤ s := (mem_Ioi.mp hs).le
  let W := fun z => exp (max (osc9Z x t-z) 0 * (-s))
  have he (u : ℝ) : W (osc9Z x u) = var9Weight (var9H x t u) s := by
    rw [var9Weight,if_neg (not_lt_of_ge h0)]
    unfold W var9H
    congr 1
    ring
  have hp : Pg9 (fun u => W (osc9Z x u)) := by
    apply (Pg9.cn 1).mono
    · exact Real.continuous_exp.comp ((var9_major x t).1.mul (continuous_const (y := -s)))
    intro u
    unfold W
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (neg_nonpos.mpr h0))
  refine h.test (W := W) (a := var9H x t) (s := s) hp (fun _ _ => exp_pos _) ⟨hf.1,?_⟩ ?_ he
  · intro u hu v hv a b ha hb hab
    have hl := hf.2 hu hv ha hb hab
    simp only [W,log_exp,smul_eq_mul] at hl ⊢
    have hi : max (osc9Z x t-(a*u+b*v)) 0 ≤
        a*max (osc9Z x t-u) 0 + b*max (osc9Z x t-v) 0 := by
      apply max_le
      · linarith only [congrArg (fun w => w*osc9Z x t) hab,
          mul_le_mul_of_nonneg_left (le_max_left (osc9Z x t-u) 0) ha,
          mul_le_mul_of_nonneg_left (le_max_left (osc9Z x t-v) 0) hb]
      exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    linarith only [hl,mul_le_mul_of_nonneg_right hi h0]
  intro u hu v hv huv
  simp only [W,log_exp]
  exact add_le_add (hg hu hv huv) (mul_le_mul_of_nonpos_right
    (max_le_max (sub_le_sub_left huv _) le_rfl) (neg_nonpos.mpr h0))

end Selection
