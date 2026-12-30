import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The crossing of the two-coordinate distribution function and its
one-coordinate replacement. The sign is +1 for the upper comparison
and -1 for the lower comparison. -/
noncomputable section
open Real Set
namespace MergeLaw

def scaled (F : ℝ → ℝ) (a t : ℝ) := if a = 0 then 1 else F (t/a)
def radius (p c d : ℝ) := (c^p + d^p)^(1/p)
def hazard (F : ℝ → ℝ) (s : ℝ) := -log (F (exp s))
def profile (F : ℝ → ℝ) (σ s : ℝ) := σ * log (hazard F s)
def gap (F : ℝ → ℝ) (σ c d r t : ℝ) :=
  σ*(scaled F c t * scaled F d t - scaled F r t)

variable {F f : ℝ → ℝ} {σ p c d r t x y : ℝ}

theorem radius_pow (hp : 0 < p) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    radius p c d ^ p = c^p+d^p := by
  unfold radius
  rw [← Real.rpow_mul (by positivity : 0 ≤ c^p+d^p),one_div,inv_mul_cancel₀ hp.ne',rpow_one]

theorem radius_gt (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) :
    c < radius p c d ∧ d < radius p c d := by
  have hr : 0 ≤ radius p c d := by unfold radius; positivity
  constructor
  · apply lt_of_not_ge
    intro h
    have hh := Real.rpow_le_rpow hr h hp.le
    rw [radius_pow hp hc.le hd.le] at hh
    linarith only [hh,rpow_pos_of_pos hd p]
  apply lt_of_not_ge
  intro h
  have hh := Real.rpow_le_rpow hr h hp.le
  rw [radius_pow hp hc.le hd.le] at hh
  linarith only [hh,rpow_pos_of_pos hc p]

theorem increment (h : ConcaveOn ℝ univ f) (hxy : x < y) (hd : 0 < d) :
    f (y+d) - f y ≤ f (x+d) - f x ∧
      (StrictConcaveOn ℝ univ f → f (y+d) - f y < f (x+d) - f x) := by
  let u := d/(y+d-x)
  let v := (y-x)/(y+d-x)
  have hD : 0 < y+d-x := by linarith
  have hu : 0 < u := div_pos hd hD
  have hv : 0 < v := div_pos (sub_pos.mpr hxy) hD
  have he : u+v = 1 := by unfold u v; field_simp; ring
  have he' : v+u = 1 := (add_comm _ _).trans he
  have ha : u • x + v • (y+d) = y := by
    simp only [smul_eq_mul,u,v]
    field_simp
    ring
  have hb : v • x + u • (y+d) = x+d := by
    simp only [smul_eq_mul,u,v]
    field_simp
    ring
  have ht : x ≠ y+d := by linarith
  constructor
  · have h₁ := h.2 (mem_univ x) (mem_univ (y+d)) hu.le hv.le he
    have h₂ := h.2 (mem_univ x) (mem_univ (y+d)) hv.le hu.le he'
    rw [ha] at h₁
    rw [hb] at h₂
    simp only [smul_eq_mul] at h₁ h₂
    linarith only [h₁,h₂,congrArg (· * f x) he,congrArg (· * f (y+d)) he]
  intro hs
  have h₁ := hs.2 (mem_univ x) (mem_univ (y+d)) ht hu hv he
  have h₂ := hs.2 (mem_univ x) (mem_univ (y+d)) ht hv hu he'
  rw [ha] at h₁
  rw [hb] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith only [h₁,h₂,congrArg (· * f x) he,congrArg (· * f (y+d)) he]

theorem signed_log {a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hb : 0 < b) :
    (0 ≤ σ*(log a-log b) ↔ 0 ≤ σ*(a-b)) ∧
    (0 < σ*(log a-log b) ↔ 0 < σ*(a-b)) := by
  rcases hσ with rfl|rfl
  · simp only [one_mul,sub_nonneg,sub_pos,log_lt_log_iff hb ha,log_le_log_iff hb ha,and_self]
  simp only [neg_one_mul,neg_sub,sub_nonneg,sub_pos,log_lt_log_iff ha hb,log_le_log_iff ha hb,
    and_self]

theorem hazard_pos (hF : ∀ u, 0 < u → 0 < F u ∧ F u < 1) (s : ℝ) :
    0 < hazard F s := neg_pos.mpr (log_neg (hF _ (exp_pos s)).1 (hF _ (exp_pos s)).2)

def ratio (F : ℝ → ℝ) (r c t : ℝ) := hazard F (log (t/c)) / hazard F (log (t/r))

theorem ratio_order (hF : ∀ u, 0 < u → 0 < F u ∧ F u < 1)
    (hσ : σ = 1 ∨ σ = -1) (hf : ConcaveOn ℝ univ (profile F σ))
    (hc : 0 < c) (hcr : c < r) (hx : 0 < x) (hxy : x < y) :
    0 ≤ σ*(ratio F r c x-ratio F r c y) ∧
      (StrictConcaveOn ℝ univ (profile F σ) → 0 < σ*(ratio F r c x-ratio F r c y)) := by
  have hr := hc.trans hcr
  have hy := hx.trans hxy
  have he := increment hf (log_lt_log (div_pos hx hr) (div_lt_div_of_pos_right hxy hr))
    (sub_pos.mpr (log_lt_log hc hcr))
  have hshift (a : ℝ) (ha : 0 < a) : log (a/r)+(log r-log c) = log (a/c) := by
    rw [log_div ha.ne' hr.ne',log_div ha.ne' hc.ne']
    ring
  rw [hshift x hx,hshift y hy] at he
  unfold profile at he
  have hl := signed_log hσ
    (show 0 < ratio F r c x from div_pos (hazard_pos hF _) (hazard_pos hF _))
    (show 0 < ratio F r c y from div_pos (hazard_pos hF _) (hazard_pos hF _))
  have hl' (a : ℝ) : log (ratio F r c a) =
      log (hazard F (log (a/c))) - log (hazard F (log (a/r))) :=
    log_div (hazard_pos hF _).ne' (hazard_pos hF _).ne'
  rw [hl' x,hl' y] at hl
  exact ⟨hl.1.mp (by linarith only [he.1]),fun hs => hl.2.mp (by linarith only [he.2 hs])⟩

theorem gap_sign (hF : ∀ u, 0 < u → 0 < F u ∧ F u < 1)
    (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t) :
    (0 ≤ σ*(1-ratio F r c t-ratio F r d t) ↔ 0 ≤ gap F σ c d r t) ∧
    (0 < σ*(1-ratio F r c t-ratio F r d t) ↔ 0 < gap F σ c d r t) := by
  have h := signed_log hσ (mul_pos (hF _ (div_pos ht hc)).1 (hF _ (div_pos ht hd)).1)
    (hF _ (div_pos ht hr)).1
  have e : σ*(1-ratio F r c t-ratio F r d t) * hazard F (log (t/r)) =
      σ*(log (F (t/c)*F (t/d))-log (F (t/r))) := by
    rw [mul_assoc,sub_mul,sub_mul,ratio,ratio,div_mul_cancel₀ _ (hazard_pos hF _).ne',
      div_mul_cancel₀ _ (hazard_pos hF _).ne',log_mul (hF _ (div_pos ht hc)).1.ne'
        (hF _ (div_pos ht hd)).1.ne']
    simp only [hazard,exp_log (div_pos ht hr),exp_log (div_pos ht hc),exp_log (div_pos ht hd)]
    ring
  rw [← e,mul_nonneg_iff_of_pos_right (hazard_pos hF _),
    mul_pos_iff_of_pos_right (hazard_pos hF _)] at h
  simpa only [gap,scaled,if_neg hc.ne',if_neg hd.ne',if_neg hr.ne'] using h

theorem gap_cross (hF : ∀ u, 0 < u → 0 < F u ∧ F u < 1)
    (hσ : σ = 1 ∨ σ = -1) (hf : ConcaveOn ℝ univ (profile F σ))
    (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hxy : x < y)
    (hg : 0 ≤ gap F σ c d (radius p c d) x) :
    0 ≤ gap F σ c d (radius p c d) y ∧
    (StrictConcaveOn ℝ univ (profile F σ) → 0 < gap F σ c d (radius p c d) y) := by
  obtain ⟨hr,hr'⟩ := radius_gt hp hc hd
  have H := hc.trans hr
  have ha := (gap_sign hF hσ hc hd H hx).1.mpr hg
  have hb := gap_sign hF hσ hc hd H (hx.trans hxy)
  have hu := ratio_order hF hσ hf hc hr hx hxy
  have hv := ratio_order hF hσ hf hd hr' hx hxy
  exact ⟨hb.1.mp (by linarith only [ha,hu.1,hv.1]),
    fun hs => hb.2.mp (by linarith only [ha,hu.2 hs,hv.1])⟩

end MergeLaw
