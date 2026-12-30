import Mix9Contact
import Mix9FTC
noncomputable section
open Real Set MeasureTheory Filter
namespace Selection

def mix9E (f T : ℝ → ℝ) (A D z s : ℝ) :=
  f (max z (T s)) - (A+s*D)*(max z (T s)-z)
def mix9H (T : ℝ → ℝ) (D z s : ℝ) := D * max (T s-z) 0

variable {S : Set ℝ} {f T : ℝ → ℝ} {a c A D z : ℝ}

theorem Mix9Contact.bound (h : Mix9Contact S f a c A D T)
    (hf : ConcaveOn ℝ S f) (s t : ℝ) :
    f (max z (T t)) - (A+s*D)*max z (T t) ≤
      f (max z (T s)) - (A+s*D)*max z (T s) := by
  rcases le_or_gt z (T s) with hzs|hzs
  · rw [max_eq_right hzs]
    apply h.contact
    exact ⟨(h.inside t).1.trans (le_max_right _ _),
      max_le (hzs.trans (h.inside s).2) (h.inside t).2⟩
  rw [max_eq_left hzs.le]
  rcases le_or_gt (T t) z with htz|htz
  · rw [max_eq_left htz]
  rw [max_eq_right htz.le]
  have h1 := hf.slope_anti_adjacent (h.closed (h.inside s)) (h.closed (h.inside t)) hzs htz
  have hh : z ∈ Icc a c := ⟨(h.inside s).1.trans hzs.le,htz.le.trans (h.inside t).2⟩
  have h2 : (f z-f (T s))/(z-T s) ≤ A+s*D :=
    (div_le_iff₀ (sub_pos.mpr hzs)).mpr (by linarith only [h.contact s z hh])
  linarith only [(div_le_iff₀ (sub_pos.mpr htz)).mp (h1.trans h2)]

theorem Mix9Contact.envelope (h : Mix9Contact S f a c A D T)
    (hf : ConcaveOn ℝ S f) (s t : ℝ) :
    mix9E f T A D z s - (t-s)*mix9H T D z s ≤ mix9E f T A D z t := by
  have he : max (T s-z) 0 = max z (T s)-z := by
    rcases le_total z (T s) with ht|ht
    · rw [max_eq_right ht,max_eq_left (sub_nonneg.mpr ht)]
    rw [max_eq_left ht,sub_self,max_eq_right (sub_nonpos.mpr ht)]
  unfold mix9E mix9H
  rw [he]
  linarith only [h.bound (z := z) hf t s]

end Selection
