import ThresholdDivided
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The secant consequence of the weighted derivative comparison.
The coefficient range covers both 0.091 and 0.083. A collapsed secant
is the derivative, as in the large-gap comparison. -/
noncomputable section
open Set
namespace SharpGap

theorem tilt_weight_pos {κ t : ℝ} (hk : 0 ≤ κ) (hu : κ < 2/9)
    (ht : t ∈ Icc (-3 : ℝ) 3) : 0 < 1-κ*t^2/2 := by
  have ht2 : t^2 ≤ 9 := by nlinarith [ht.1, ht.2]
  linarith only [hu, mul_le_mul_of_nonneg_left ht2 hk]

/-- Apply the mean value theorem after subtracting the cubic primitive.
This identity is used only on the noncollapsed intervals. -/
theorem tilt_weight_mvt {Y : ℝ → ℝ} (hd : Differentiable ℝ Y)
    (κ r : ℝ) {a b : ℝ} (hab : b < a) :
    ∃ t ∈ Ioo b a, divided Y a b - r*(1-κ*(a^2+a*b+b^2)/6) =
      deriv Y t - r*(1-κ*t^2/2) := by
  let F := fun x : ℝ => Y x - r*(x-κ*x^3/6)
  let G := fun x : ℝ => deriv Y x - r*(1-κ*x^2/2)
  have hf (x : ℝ) : HasDerivAt F (G x) x := by
    have hx := hasDerivAt_id' x
    convert (hd x).hasDerivAt.sub
      ((hx.sub (((hx.pow 3).const_mul κ).div_const 6)).const_mul r) using 1
    unfold G
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G hab
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  refine ⟨t,ht,?_⟩
  change _ = G t
  rw [he, divided, if_neg hab.ne]
  unfold F
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- At the exact mean no sign condition on the derivative is needed.
For a larger center it suffices that the middle derivative be nonnegative. -/
theorem tilt_weight_secant {Y : ℝ → ℝ} (hd : Differentiable ℝ Y)
    {κ : ℝ} (hk : 0 ≤ κ) (hu : κ < 2/9)
    (hm : StrictMonoOn (fun t => deriv Y t / (1-κ*t^2/2)) (Icc (-3 : ℝ) 3))
    {a b c : ℝ} (hc : -3 ≤ c) (ha : a ≤ 3)
    (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a)
    (hs : (a+b+c)*deriv Y b ≤ 0) :
    0 < divided Y a b - divided Y b c := by
  let r := deriv Y b / (1-κ*b^2/2)
  let P := fun x y : ℝ => r*(1-κ*(x^2+x*y+y^2)/6)
  have hb : b ∈ Icc (-3 : ℝ) 3 := ⟨hc.trans hcb, hba.trans ha⟩
  have hpos := tilt_weight_pos hk hu hb
  have hsame : divided Y b b = P b b := by
    rw [divided,if_pos rfl]
    unfold P
    rw [show 1-κ*(b^2+b*b+b^2)/6 = 1-κ*b^2/2 by ring]
    exact (div_mul_cancel₀ _ hpos.ne').symm
  have hleft (hlt : c < b) : divided Y b c < P b c := by
    obtain ⟨t,ht,he⟩ := tilt_weight_mvt hd κ r hlt
    have ht' : t ∈ Icc (-3 : ℝ) 3 := ⟨hc.trans ht.1.le, ht.2.le.trans hb.2⟩
    have ht'' : deriv Y t / (1-κ*t^2/2) < r := hm ht' hb ht.2
    exact sub_neg.mp (he.trans_lt
      (sub_neg.mpr ((div_lt_iff₀ (tilt_weight_pos hk hu ht')).mp ht'')))
  have hright (hlt : b < a) : P a b < divided Y a b := by
    obtain ⟨t,ht,he⟩ := tilt_weight_mvt hd κ r hlt
    have ht' : t ∈ Icc (-3 : ℝ) 3 := ⟨hb.1.trans ht.1.le, ht.2.le.trans ha⟩
    have ht'' : r < deriv Y t / (1-κ*t^2/2) := hm hb ht' ht.1
    exact sub_pos.mp (he.symm.trans_gt
      (sub_pos.mpr ((lt_div_iff₀ (tilt_weight_pos hk hu ht')).mp ht'')))
  have havg : P b c ≤ P a b := by
    have hs' : (a+b+c)*r ≤ 0 := by
      unfold r
      rw [← mul_div_assoc]
      exact div_nonpos_of_nonpos_of_nonneg hs hpos.le
    unfold P
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hk (sub_nonneg.mpr hca.le)) hs']
  rw [sub_pos]
  rcases hcb.eq_or_lt with e|e
  · subst c
    exact hsame.trans_lt (havg.trans_lt (hright hca))
  refine (hleft e).trans_le (havg.trans ?_)
  rcases hba.eq_or_lt with f|f
  · subst a
    exact hsame.symm.le
  exact (hright f).le

theorem tilt_weight_shift {Y : ℝ → ℝ} (hd : Differentiable ℝ Y)
    {κ z : ℝ} (hk : 0 ≤ κ) (hu : κ < 2/9)
    (hm : StrictMonoOn (fun t => deriv Y (z+t) / (1-κ*t^2/2)) (Icc (-3 : ℝ) 3))
    {a b c : ℝ} (hc : z-3 ≤ c) (ha : a ≤ z+3)
    (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a)
    (hs : (a+b+c)/3 ≤ z) (hb : 0 ≤ deriv Y b) :
    0 < divided Y a b - divided Y b c := by
  let F := fun x => Y (z+x)
  have hf (x : ℝ) : HasDerivAt F (deriv Y (z+x)) x := by
    simpa only [Function.comp_def, mul_one] using
      (hd (z+x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_add z)
  have hslope (x y : ℝ) : divided F (x-z) (y-z) = divided Y x y := by
    have he : y-z = x-z ↔ y = x := by constructor <;> intro h <;> linarith
    rw [divided, divided, (hf (y-z)).deriv, show z+(y-z) = y by ring,
      show x-z-(y-z) = x-y by ring]
    simp only [he, F, show z+(x-z) = x by ring, show z+(y-z) = y by ring]
  rw [← hslope a b, ← hslope b c]
  have hm' : StrictMonoOn (fun t => deriv F t / (1-κ*t^2/2)) (Icc (-3 : ℝ) 3) := by
    intro x hx y hy hxy
    change deriv F x / _ < deriv F y / _
    rw [(hf x).deriv,(hf y).deriv]
    exact hm hx hy hxy
  refine tilt_weight_secant (fun x => (hf x).differentiableAt) hk hu hm'
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  rw [(hf (b-z)).deriv, show z+(b-z) = b by ring]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hb

/-- The Gaussian specialization has positive derivative for every positive order. -/
theorem tilt_weight_gaussian {n : ℕ} {p v : Fin n → ℝ} (hp : Selection.Law p)
    {β κ z : ℝ} (hβ : 0 < β) (hk : 0 ≤ κ) (hu : κ < 2/9)
    (hm : StrictMonoOn
      (fun t => deriv (fun x => Selection.gaussianJ p v x ^ β) (z+t) / (1-κ*t^2/2))
      (Icc (-3 : ℝ) 3))
    {a b c : ℝ} (hc : z-3 ≤ c) (ha : a ≤ z+3)
    (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a) (hs : (a+b+c)/3 ≤ z) :
    let Y := fun x => Selection.gaussianJ p v x ^ β
    0 < divided Y a b - divided Y b c := by
  have hJ := Selection.gaussianJ_differentiable hp v
  have hpos := Selection.gaussianJ_pos hp v
  have hd : Differentiable ℝ (fun x => Selection.gaussianJ p v x ^ β) :=
    fun x => ((hJ x).hasDerivAt.rpow_const (p := β) (Or.inl (hpos x).ne')).differentiableAt
  apply tilt_weight_shift hd hk hu hm hc ha hcb hba hca hs
  rw [score_deriv_rewrite hJ hpos]
  exact (mul_pos (Real.rpow_pos_of_pos (hpos b) β)
    (mul_pos hβ (div_pos (Selection.gaussianJ_deriv_pos hp v b) (hpos b)))).le

/-- The short-span criterion only needs the derivative comparison at the
arithmetic mean of the three tests. -/
theorem tilt_weight_short {n : ℕ} {p v : Fin n → ℝ} (hp : Selection.Law p)
    {β κ : ℝ} (hβ : 0 < β) (hk : 0 ≤ κ) (hu : κ < 2/9)
    {a b c : ℝ} (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a) (hg : a-c ≤ 9/2)
    (hm : StrictMonoOn
      (fun t => deriv (fun x => Selection.gaussianJ p v x ^ β) ((a+b+c)/3+t) / (1-κ*t^2/2))
      (Icc (-3 : ℝ) 3)) :
    let Y := fun x => Selection.gaussianJ p v x ^ β
    0 < divided Y a b - divided Y b c :=
  tilt_weight_gaussian hp hβ hk hu hm (by linarith) (by linarith) hcb hba hca le_rfl

end SharpGap
