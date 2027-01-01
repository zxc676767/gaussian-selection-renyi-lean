import Gauss15Edge
import Tri8Ray

noncomputable section
open Set MeasureTheory
namespace Selection

def gauss15Ray (a b : ℂ) (t : ℝ) :=
  a*gauss15Edge (a*t) (b*t) + b*gauss15Edge (b*t) (a*t)

def gauss15P (a b : ℂ) : ℂ := 1/3 + ∫ t in (0:ℝ)..1, gauss15Ray a b t

theorem gauss15_p_real (a b : ℝ) : gauss15P a b = (tri8Prob a b:ℂ) := by
  unfold gauss15P tri8Prob
  rw [Complex.ofReal_add,←intervalIntegral.integral_ofReal]
  simp only [gauss15Ray,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.ofReal_mul,←gauss15_edge_real]

theorem gauss15_p_swap (a b : ℂ) : gauss15P a b = gauss15P b a := by
  have h : gauss15Ray a b = gauss15Ray b a := funext fun _ => add_comm _ _
  rw [gauss15P,gauss15P,h]

theorem gauss15_edge_continuous {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun z => gauss15Edge (a z) (b z)) := by
  simpa only [Function.comp_def,Function.uncurry] using gauss15_edge_cont.comp (ha.prod_mk hb)

theorem gauss15_slope_continuous {X : Type*} [TopologicalSpace X] {a b u v : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => gauss15Slope (a z) (b z) (u z) (v z)) := by
  have he := gauss15_edge_continuous ha hb
  have hr : Continuous (fun z => gauss15R (a z) (b z)) := by
    simpa only [Function.comp_def,Function.uncurry] using gauss15_r_cont.comp (ha.prod_mk hb)
  unfold gauss15Slope
  exact ((((ha.mul hu).neg.div_const 2).mul he).add
    (((continuous_const.mul hv).sub hu).mul hr))

theorem gauss15_ray_continuous {X : Type*} [TopologicalSpace X]
    {a b : X → ℂ} {t : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun z => gauss15Ray (a z) (b z) (t z)) := by
  have ha' := ha.mul (Complex.continuous_ofReal.comp ht)
  have hb' := hb.mul (Complex.continuous_ofReal.comp ht)
  exact (ha.mul (gauss15_edge_continuous ha' hb')).add
    (hb.mul (gauss15_edge_continuous hb' ha'))

theorem gauss15_p_cont : Continuous (Function.uncurry gauss15P) := by
  let f := fun (p : ℂ × ℂ) => gauss15Ray p.1 p.2
  have h : Continuous (Function.uncurry f) :=
    gauss15_ray_continuous (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      continuous_snd
  exact continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1)

end Selection