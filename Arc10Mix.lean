import Arc10Weight
import Arc10Sign

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def arc10Ratio (s x t : ℝ) := gaussianPhi (t-s)/gaussianPhi (t-x)

theorem arc10_pos (s x t : ℝ) : 0 < arc10Ratio s x t :=
  div_pos (gaussianPhi_pos _) (gaussianPhi_pos _)

theorem arc10_mono {s x : ℝ} (hs : x < s) : StrictMono (arc10Ratio s x) := by
  have h : StrictMono (fun t => osc9Z s t-osc9Z x t) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [((osc9_zdiff s t).sub (osc9_zdiff x t)).deriv]
    exact sub_pos.mpr (gaussianOmega_strictAnti (sub_lt_sub_left hs _))
  intro t u hu
  have ht := exp_lt_exp.mpr (h hu)
  simpa only [arc10Ratio,osc9Z,exp_sub,exp_log (gaussianPhi_pos _)] using ht

theorem arc10_anti {s x : ℝ} (hs : s < x) : StrictAnti (arc10Ratio s x) := by
  intro t u hu
  have h := one_div_lt_one_div_of_lt (arc10_pos x s t) (arc10_mono hs hu)
  simpa only [arc10Ratio,one_div,inv_div] using h

theorem arc10_mix {d x e u v : ℝ} (hl : d < x) (hr : x < e) (h : u < v) :
    ∃ b > (0:ℝ), ∃ c > (0:ℝ), arc10F d x e b c u = 0 ∧ arc10F d x e b c v = 0 := by
  let L := arc10Ratio d x
  let U := arc10Ratio e x
  have hL : L v < L u := arc10_anti hl h
  have hU : U u < U v := arc10_mono hr h
  let B := U v-U u
  let C := L u-L v
  let D := B*L u+C*U u
  have hb : 0 < B := sub_pos.mpr hU
  have hc : 0 < C := sub_pos.mpr hL
  have hd : 0 < D := add_pos (mul_pos hb (arc10_pos _ _ _)) (mul_pos hc (arc10_pos _ _ _))
  have hs (t : ℝ) (he : B*L t+C*U t = D) : arc10F d x e (B/D) (C/D) t = 0 := by
    have hf : B/D*L t+C/D*U t = 1 := by
      field_simp
      linarith only [he]
    unfold L U arc10Ratio at hf
    rw [← mul_div_assoc,← mul_div_assoc,← add_div] at hf
    exact sub_eq_zero.mpr (by simpa using (div_eq_iff (gaussianPhi_pos _).ne').mp hf)
  refine ⟨B/D,div_pos hb hd,C/D,div_pos hc hd,hs u rfl,hs v ?_⟩
  unfold D B C
  ring

theorem arc10_bend (d x e : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Arc10Bend (arc10G d x e b c) := by
  intro r s t hrs hst hr ht hs
  let f := fun y => b*arc10E d x y+c*arc10E e x y-1
  let k := b*arc10E d x s*(d-x)+c*arc10E e x s*(e-x)
  have h (y : ℝ) : f s + k*(y-s) ≤ f y := by
    unfold f k
    linarith only [mul_le_mul_of_nonneg_left (arc10_exp d x s y) hb.le,
      mul_le_mul_of_nonneg_left (arc10_exp e x s y) hc.le]
  have hp (y : ℝ) : 0 < gaussianPDFReal 0 1 (y-x) := by
    rw [← gaussianPhi_mul_omega]
    exact mul_pos (gaussianPhi_pos _) (gaussianOmega_pos _)
  have ha : f r ≤ 0 := nonpos_of_mul_nonpos_right hr (hp r)
  have hz : f t ≤ 0 := nonpos_of_mul_nonpos_right ht (hp t)
  have hw : 0 ≤ f s := nonneg_of_mul_nonneg_right hs (hp s)
  have hk : 0 ≤ k := by
    by_contra! hh
    linarith only [hw,h r,ha,mul_pos_of_neg_of_neg hh (sub_neg.mpr hrs)]
  have hm : 0 ≤ k*(t-s) := mul_nonneg hk (sub_nonneg.mpr hst.le)
  have hs' : f s = 0 := by linarith only [hw,h t,hz,hm]
  have ht' : f t = 0 := by linarith only [hw,h t,hz,hm]
  exact ⟨mul_eq_zero_of_right _ hs',mul_eq_zero_of_right _ ht'⟩

end Selection
