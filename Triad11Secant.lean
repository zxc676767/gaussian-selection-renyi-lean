import Triad11Weight

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap
variable {ε : ℝ} {Y : ℝ → ℝ} {a b c : ℝ}

def triad11Average (ε a b : ℝ) :=
  1-sharp9Kappa*(a^2+a*b+b^2)/6-ε*(a+b)/2+
    triad11Tau*(a^3+a^2*b+a*b^2+b^3)/4

theorem triad11_mvt (ε : ℝ) (hd : Differentiable ℝ Y) (r : ℝ) (hab : b < a) :
    ∃ t ∈ Ioo b a, divided Y a b-r*triad11Average ε a b =
      deriv Y t-r*triad11Weight ε t := by
  let F := fun x => Y x-r*(x-sharp9Kappa*x^3/6-ε*x^2/2+triad11Tau*x^4/4)
  let D := fun x => deriv Y x-r*triad11Weight ε x
  have h (x : ℝ) : HasDerivAt F (D x) x := by
    have hx := hasDerivAt_id' x
    have h0 := (hx.sub (((hx.pow 3).const_mul sharp9Kappa).div_const 6)).sub
      (((hx.pow 2).const_mul ε).div_const 2)
    convert (hd x).hasDerivAt.sub
      ((h0.add (((hx.pow 4).const_mul triad11Tau).div_const 4)).const_mul r) using 1
    unfold D triad11Weight
    push_cast
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D hab
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  refine ⟨t,ht,?_⟩
  change _ = D t
  rw [he,divided,if_neg hab.ne]
  unfold F triad11Average
  field_simp [(sub_pos.mpr hab).ne']
  ring

theorem triad11_average (hac : c < a) (hz : a+b+c = 0) (h : 8*ε ≤ triad11Tau*(a-c)^2) :
    triad11Average ε b c ≤ triad11Average ε a b := by
  have h1 : (a-c)^2/4 ≤ a^2+b^2+c^2+a*b+a*c+b*c := by
    linarith only [sq_nonneg (a+b+c),sq_nonneg (a+c),sq_nonneg b]
  have h2 : 0 ≤ triad11Tau*(a^2+b^2+c^2+a*b+a*c+b*c)/4 - ε/2 := by
    unfold triad11Tau at h ⊢
    linarith only [h1,h]
  have h3 : sharp9Kappa*(a-c)*(a+b+c) = 0 := by rw [hz,mul_zero]
  unfold triad11Average
  linarith only [h3,mul_nonneg (sub_nonneg.mpr hac.le) h2]

theorem triad11_secant (hd : Differentiable ℝ Y) (hdb : 0 < deriv Y b)
    (hz : a+b+c = 0) (h : 8*ε ≤ triad11Tau*(a-c)^2)
    (hl : c < b) (hr : b < a)
    (hw : ∀ t ∈ Icc c a, 0 < triad11Weight ε t)
    (hm : StrictMonoOn (fun t => deriv Y t / triad11Weight ε t) (Icc c a)) :
    0 < divided Y a b - divided Y b c := by
  let r := deriv Y b / triad11Weight ε b
  have hb : b ∈ Icc c a := ⟨hl.le,hr.le⟩
  have hp : 0 < r := div_pos hdb (hw b hb)
  obtain ⟨v,hv,ev⟩ := triad11_mvt ε hd r hl
  obtain ⟨u,hu,eu⟩ := triad11_mvt ε hd r hr
  have hv' : v ∈ Icc c a := ⟨hv.1.le,(hv.2.trans hr).le⟩
  have hu' : u ∈ Icc c a := ⟨(hl.trans hu.1).le,hu.2.le⟩
  have h1 : deriv Y v / triad11Weight ε v < r := hm hv' hb hv.2
  have h2 : r < deriv Y u / triad11Weight ε u := hm hb hu' hu.1
  linarith only [ev,eu,(div_lt_iff₀ (hw v hv')).mp h1,(lt_div_iff₀ (hw u hu')).mp h2,
    mul_le_mul_of_nonneg_left (triad11_average (hl.trans hr) hz h) hp.le]

end Selection
