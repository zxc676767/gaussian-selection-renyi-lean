import Sharp9Interval
import NearAnchor

/-! A one-dimensional test for a critical weighted secant. The test
is non-strict and uses the product with all offsets set to zero. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp9Ratio (κ x : ℝ) := κ*x/(1-κ*x^2/2)

def sharp9H (p v : Fin n → ℝ) (β x : ℝ) :=
  β*gaussianM p v x - deriv (gaussianM p v) x / gaussianM p v x

def Sharp9Test (κ β r : ℝ) : Prop := 0 < κ ∧ κ < 19/100 ∧
  ∀ t ∈ Ioo (-r) (2*r/3), 0 ≤ tiltMargin (gaussianJ (nearUniform 3) 0) β κ t

theorem sharp9_weight (hk : 0 < κ) (hu : κ < 19/100) (hx : x ∈ Icc (-16/5:ℝ) (16/5)) :
    0 < 1-κ*x^2/2 := by
  have hs : x^2 ≤ 256/25 := by nlinarith [hx.1,hx.2]
  nlinarith only [mul_le_mul_of_nonneg_left hs hk.le,hu]

theorem sharp9_ratio_strict (hk : 0 < κ) (hu : κ < 19/100) (hx : -16/5 ≤ x)
    (hy : y ≤ 16/5) (h : x < y) : sharp9Ratio κ x < sharp9Ratio κ y := by
  have hd := sharp9_weight hk hu ⟨hx,h.le.trans hy⟩
  have he := sharp9_weight hk hu ⟨hx.trans h.le,hy⟩
  have hs : 0 < 1+κ*x*y/2 := by
    nlinarith only [hd,he,mul_nonneg hk.le (sq_nonneg (x+y))]
  unfold sharp9Ratio
  rw [div_lt_div_iff₀ hd he]
  linarith only [mul_pos (mul_pos hk (sub_pos.mpr h)) hs]

theorem sharp9_formula (hp : Law p) (v : Fin n → ℝ) (β : ℝ)
    (hw : 0 < 1-κ*x^2/2) :
    tiltMargin (gaussianJ p v) β κ x =
      (sharp9H p v β (-x) - sharp9Ratio κ (-x)) *
      (gaussianJ p v x * deriv (gaussianJ p v) x * (1-κ*x^2/2)) := by
  unfold sharp9H sharp9Ratio tiltMargin
  rw [nearSecond_eq hp]
  unfold gaussianM nearSecond
  rw [neg_neg,neg_sq,sub_mul (β * _ - _) (κ * (-x) / _),
    mul_left_comm (κ * (-x) / _) (_ * _) _,div_mul_cancel₀ _ hw.ne']
  have hJ := gaussianJ_pos hp v x
  have hD := gaussianJ_deriv_pos hp v x
  field_simp
  ring

theorem sharp9_point {r : ℝ} (hc : Sharp9Test κ β r) (hr : r ≤ 16/5)
    (hy : y ∈ Ioo (-(2*r/3)) r) :
    sharp9Ratio κ y ≤ sharp9H (nearUniform 3) 0 β y := by
  have hw : 0 < 1-κ*(-y)^2/2 :=
    sharp9_weight hc.1 hc.2.1 ⟨by linarith only [hr,hy.2],by linarith only [hr,hy.1]⟩
  have hm := hc.2.2 (-y) ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have h := nearUniform_law (by decide : 0 < 3)
  rw [sharp9_formula h _ _ hw,neg_neg] at hm
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hm
    (mul_pos (mul_pos (gaussianJ_pos h _ _) (gaussianJ_deriv_pos h _ _)) hw))

theorem sharp9_translate (hp : Law p) (v : Fin n → ℝ) (β κ z x : ℝ) :
    tiltMargin (fun t => gaussianJ p v (z+t)) β κ x =
      (gaussianJ p v (z+x)*deriv (deriv (gaussianJ p v)) (z+x) -
        (1-β)*(deriv (gaussianJ p v) (z+x))^2)*(1-κ*x^2/2) +
        κ*x*(gaussianJ p v (z+x) * deriv (gaussianJ p v) (z+x)) := by
  unfold tiltMargin
  rw [show deriv (fun t => gaussianJ p v (z+t)) =
        fun t => deriv (gaussianJ p v) (z+t) from
      funext fun t => (tilt_translate (gaussianJ_differentiable hp v) z t).deriv,
    (tilt_translate (gaussianJ_twice hp v) z x).deriv]

theorem sharp9_lift (hp : Law p) {r : ℝ} (hc : Sharp9Test κ β r) (hr : r ≤ 16/5)
    (hx : -x ∈ Ioo (-(2*r/3)) y) (hy : y < r)
    (he : gaussianM (nearUniform 3) 0 y = gaussianM p v (-(z+x)))
    (hd : deriv (gaussianM p v) (-(z+x)) ≤ deriv (gaussianM (nearUniform 3) 0) y) :
    0 < tiltMargin (fun t => gaussianJ p v (z+t)) β κ x := by
  have h := (sharp9_ratio_strict hc.1 hc.2.1 (by linarith only [hr,hx.1] : -16/5 ≤ -x)
    (hy.le.trans hr) hx.2).trans_le (sharp9_point hc hr ⟨hx.1.trans hx.2,hy⟩)
  have hw : 0 < 1-κ*x^2/2 := sharp9_weight hc.1 hc.2.1
    ⟨by linarith only [hr,hx.2,hy],by linarith only [hr,hx.1]⟩
  have hs : sharp9Ratio κ (-x) < sharp9H p v β (-(z+x)) := by
    unfold sharp9H at h ⊢
    rw [he] at h
    exact h.trans_le (sub_le_sub_left (div_le_div_of_nonneg_right hd
      (gaussianM_pos hp _ _).le) _)
  have hJ := gaussianJ_pos hp v (z+x)
  have hD := gaussianJ_deriv_pos hp v (z+x)
  have hpos := mul_pos (sub_pos.mpr hs) (mul_pos (mul_pos hJ hD) hw)
  rw [sharp9_translate hp]
  convert hpos using 1
  unfold sharp9H sharp9Ratio
  rw [nearSecond_eq hp]
  unfold gaussianM nearSecond
  rw [neg_neg,neg_sq,sub_mul (β * _ - _) (κ * (-x) / _),
    mul_left_comm (κ * (-x) / _) (_ * _) _,div_mul_cancel₀ _ hw.ne']
  field_simp
  ring

end Selection


