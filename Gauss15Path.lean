import Gauss15Jet
import Tri8Point

noncomputable section
open Complex Set MeasureTheory
namespace Selection

def gauss15Clip (t : ℝ) := min 1 (max 0 t)

theorem gauss15_clip (t : ℝ) : gauss15Clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem gauss15_clip_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : gauss15Clip t = t :=
  by rw [gauss15Clip,max_eq_right ht.1,min_eq_right ht.2]

def Gauss15Safe (a b : ℂ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, gauss15P (a*t) (b*t) ≠ 0

def gauss15D (a b : ℂ) (t : ℝ) :=
  let s := gauss15Clip t
  gauss15Ray a b s / gauss15P (a*s) (b*s)

def gauss15L (a b : ℂ) : ℂ :=
  log (1/3) + ∫ t in (0:ℝ)..1, gauss15D a b t

theorem gauss15_log_swap (a b : ℂ) : gauss15L a b = gauss15L b a := by
  have h : gauss15D a b = gauss15D b a := by
    funext t
    unfold gauss15D
    dsimp only
    rw [gauss15_p_swap]
    unfold gauss15Ray
    rw [add_comm]
  rw [gauss15L,gauss15L,h]

theorem gauss15_safe_real (a b : ℝ) : Gauss15Safe a b := by
  intro t _
  rw [←ofReal_mul,←ofReal_mul,gauss15_p_real,←tri8_mass_eval]
  exact ofReal_ne_zero.mpr (tri8_mass_pos _ _).ne'

theorem gauss15_path (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gauss15P (a*s) (b*s)) (gauss15Ray a b t) t := by
  have h (c z : ℂ) : HasDerivAt (fun w : ℂ => c*w) c z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
  exact (gauss15_p_deriv (h a) (h b) (t:ℂ)).comp_ofReal

theorem gauss15_d_continuous {X : Type*} [TopologicalSpace X]
    {a b : X → ℂ} {t : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ht : Continuous t) (hs : ∀ z, Gauss15Safe (a z) (b z)) :
    Continuous (fun z => gauss15D (a z) (b z) (t z)) := by
  have h : Continuous (fun z => gauss15Clip (t z)) :=
    continuous_const.min (continuous_const.max ht)
  have hr := gauss15_ray_continuous ha hb h
  have hi := continuous_ofReal.comp h
  have hp := gauss15_p_cont.comp ((ha.mul hi).prod_mk (hb.mul hi))
  exact hr.div hp (fun z => hs z _ (gauss15_clip _))

theorem gauss15_l_continuous {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hs : ∀ z, Gauss15Safe (a z) (b z)) :
    Continuous (fun z => gauss15L (a z) (b z)) := by
  let f := fun z => gauss15D (a z) (b z)
  have h : Continuous (Function.uncurry f) :=
    gauss15_d_continuous (ha.comp continuous_fst) (hb.comp continuous_fst) continuous_snd
      (fun p => hs p.1)
  exact continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1)

end Selection