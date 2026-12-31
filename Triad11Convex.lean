import Triad11Orbit
import FisherConvex

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

def Triad11Mix (F : ℝ → ℝ) : Prop :=
  ∃ w : Triad11Vec → ℝ, (∀ x, 0 ≤ w x) ∧
    ∀ s, Integrable (fun x => exp (-triad11Sum x*s)*w x) ∧
      (∫ x, exp (-triad11Sum x*s)*w x) = F s

variable {F D E : ℝ → ℝ} {a b u v : ℝ}

theorem triad11_exp_convex (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a+b = 1)
    (s t r : ℝ) : exp (r*(a*s+b*t)) ≤ a*exp (r*s)+b*exp (r*t) := by
  have h := convexOn_exp.2 (mem_univ (r*s)) (mem_univ (r*t)) ha hb hz
  simp only [smul_eq_mul] at h
  rwa [show r*(a*s+b*t) = a*(r*s)+b*(r*t) by ring]

theorem Triad11Mix.convex (h : Triad11Mix F) : ConvexOn ℝ univ F := by
  obtain ⟨w,hw,h⟩ := h
  refine ⟨convex_univ,?_⟩
  intro s _ t _ a b ha hb hz
  simp only [smul_eq_mul]
  rw [← (h (a*s+b*t)).2,← (h s).2,← (h t).2,← integral_mul_left,← integral_mul_left,
    ← integral_add ((h s).1.const_mul a) ((h t).1.const_mul b)]
  apply integral_mono (h _).1 (((h s).1.const_mul a).add'' ((h t).1.const_mul b))
  intro x
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right (triad11_exp_convex ha hb hz s t
    (-triad11Sum x)) (hw x)]

theorem Triad11Mix.gap (h : Triad11Mix F) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a+b = 1)
    (u v : ℝ) : Triad11Mix (fun s => a*F (u+s)+b*F (v+s)-F ((a*u+b*v)+s)) := by
  obtain ⟨w,hw,h⟩ := h
  let G := fun s x => exp (-triad11Sum x*s)*w x
  let c := a*u+b*v
  let W := fun x => a*G u x+b*G v x-G c x
  have hW (x) : 0 ≤ W x := by
    unfold W G c
    linarith only [mul_le_mul_of_nonneg_right (triad11_exp_convex ha hb hz u v
      (-triad11Sum x)) (hw x)]
  refine ⟨W,hW,?_⟩
  intro s
  have he : (fun x => exp (-triad11Sum x*s)*W x) =
      fun x => a*G (u+s) x+b*G (v+s) x-G (c+s) x := by
    funext x
    unfold W G
    rw [mul_add (-triad11Sum x) u s,mul_add (-triad11Sum x) v s,
      mul_add (-triad11Sum x) c s,exp_add,exp_add,exp_add]
    ring
  rw [he]
  have ha' : Integrable (fun x => a*G (u+s) x) := (h (u+s)).1.const_mul _
  have hb' : Integrable (fun x => b*G (v+s) x) := (h (v+s)).1.const_mul _
  have hc' : Integrable (G (c+s)) := (h (c+s)).1
  refine ⟨(ha'.add'' hb').sub' hc',?_⟩
  have hf (z) : (∫ x, G z x) = F z := (h z).2
  rw [integral_sub (ha'.add'' hb') hc',integral_add ha' hb',
    integral_mul_left,integral_mul_left,hf,hf,hf]

end Selection
