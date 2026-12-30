import Mix9Envelope
import Mathlib.Analysis.Convex.Continuous

noncomputable section
open Real Set MeasureTheory Filter
namespace Selection

theorem mix9_continuous {E H : ℝ → ℝ}
    (h : ∀ s t, E s - (t-s)*H s ≤ E t) : Continuous E := by
  have hc : ConvexOn ℝ univ E := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    let z := a*x+b*y
    change E z ≤ _
    have h1 := mul_le_mul_of_nonneg_left (h z x) ha
    have h2 := mul_le_mul_of_nonneg_left (h z y) hb
    have h3 : a*x+b*y=z := rfl
    linarith only [h1,h2,congrArg (fun t => t*E z) hab,
      congrArg (fun t => t*z*H z) hab,congrArg (fun t => t*H z) h3]
  exact continuous_iff_continuousAt.mpr fun x =>
    (hc.continuousOn isOpen_univ).continuousAt univ_mem

theorem Mix9Contact.integrate {S : Set ℝ} {f T : ℝ → ℝ} {a c A D : ℝ}
    (h : Mix9Contact S f a c A D T) (hf : ConcaveOn ℝ S f) (z : ℝ) :
    D * (∫ s in (0:ℝ)..1, max (T s-z) 0) =
      (f (max z (T 0)) - A*(max z (T 0)-z)) -
        (f (max z (T 1)) - (A+D)*(max z (T 1)-z)) := by
  have hc := mix9_continuous (h.envelope (z := z) hf)
  have ha : Antitone (mix9H T D z) := by
    intro u v huv
    exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right (h.anti huv) _) le_rfl) h.positive.le
  have he := mix9_ftc _ _ hc ha.intervalIntegrable (fun x _ => h.envelope hf x)
  simpa only [mix9H,mix9E,zero_mul,add_zero,one_mul,intervalIntegral.integral_const_mul] using he

end Selection
