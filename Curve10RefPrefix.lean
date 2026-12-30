import Curve10RefEnvelope

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a b c d : ℝ} {i j k : Fin n}

theorem PriceSolution.curve10_ref_integrate (hs : PriceSolution α h p v) (ha : 0 ≤ a)
    (hb : a ≤ b)
    (hc : ∀ t : ℝ, 0 ≤ t → c+d*t ≤ gaussianM p v t) :
    c*(b-a)+d*(b^2-a^2)/2 ≤ logGap (gaussianJ p v) b-logGap (gaussianJ p v) a := by
  let F := fun t => logGap (gaussianJ p v) t - c*t - d*t^2/2
  have he (t : ℝ) : HasDerivAt F (gaussianM p v t-c-d*t) t := by
    convert ((gaussianLogGap_deriv hs.law v t).sub ((hasDerivAt_id' t).const_mul c)).sub
      ((((hasDerivAt_id' t).pow 2).const_mul d).div_const 2) using 1
    norm_num
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (he t).continuousAt.continuousWithinAt)
      (fun t _ => (he t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(he t).deriv]
    linarith only [hc t (interior_subset ht)]
  have hi := hm (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hb)) hb
  unfold F at hi
  linarith only [hi]

theorem PriceSolution.curve10_ref_prefix (hs : PriceSolution α h p v) (ha : 0 ≤ a) :
    let K := logGap (gaussianJ p v)
    3.64 ≤ K (a+3)-K a ∧ 5.60 ≤ K (a+4)-K a := by
  have h1 := hs.curve10_ref_integrate ha (b:=a+1) (c:=0.795) (d:=0.229)
    (by linarith) (fun _ ht => (hs.curve10_ref_envelope ht).1)
  have hL (b : ℝ) (hb : a+1 ≤ b) :=
    hs.curve10_ref_integrate (show 0 ≤ a+1 by linarith only [ha])
      (c:=0.59) (d:=0.39) hb (fun _ ht => (hs.curve10_ref_envelope ht).2)
  dsimp only
  constructor
  · linarith only [h1,ha,hL (a+3) (by linarith)]
  linarith only [h1,ha,hL (a+4) (by linarith)]

theorem PriceSolution.curve10_ref_area (hs : PriceSolution α h p v) (hi : 0 < p i)
    (hd : v j < v i) (hS : 10 ≤ gaussianM p v (-v j))
    (h : gaussianM p v (-v j) ≤ v i-v j) :
    let d := v i-v j
    let S := gaussianM p v (-v j)
    let U := secRate (gaussianJ p v) (v i) (v j)
    S^2/2-(d-S-3)^2/2+3.64 ≤ d*U ∧
    S^2/2-(d-S-4)^2/2+5.60 ≤ d*U ∧
    (2 ≤ d-S → d^2/2-d*S+S^2+1.60 ≤ d*U) := by
  let K := logGap (gaussianJ p v)
  let M := gaussianM p v
  let a := -v i
  let b := -v j
  obtain ⟨_,_,_,hv⟩ := hs.price
  have ha : 0 ≤ a := neg_nonneg.mpr (hv i hi).1
  have hb : b/2 ≤ M b := hs.half_gap b
  have hs' : 10 ≤ M b := hS
  have heq : v i-v j = b-a := by unfold b a;ring
  have hh : M b ≤ b-a := by rw [← heq];exact h
  have hu : (v i-v j)*secRate (gaussianJ p v) (v i) (v j) = K b-K a := by
    rw [secRate,if_neg hd.ne,mul_div_cancel₀ _ (sub_pos.mpr hd).ne']
    have hj := fun t => (gaussianJ_pos hs.law v t).ne'
    simp only [a,b,K,logGap,neg_neg,Real.log_div (hj _) (hj _)]
    ring
  have hlast (z : ℝ) (hzb : z ≤ b) : M b*(b-z)-(b-z)^2/2 ≤ K b-K z := by
    rcases hzb.eq_or_lt with h|h
    · rw [h];norm_num
    have he (t : ℝ) : HasDerivAt (fun u => K u-u^2/2) (M t-t) t := by
      convert (gaussianLogGap_deriv hs.law v t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      norm_num [M]
    obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope _ _ h
      (fun t _ => (he t).continuousAt.continuousWithinAt) (fun t _ => he t)
    have hm : M b-b ≤ M t-t := (gaussianM_difference hs.law v).antitone ht.2.le
    rw [et,le_div_iff₀ (sub_pos.mpr h)] at hm
    linear_combination hm
  have hpre : 3.64 ≤ K (a+3)-K a ∧ 5.60 ≤ K (a+4)-K a := hs.curve10_ref_prefix ha
  dsimp only
  rw [hu,heq]
  change (M b)^2/2-(b-a-M b-3)^2/2+3.64 ≤ K b-K a ∧
    (M b)^2/2-(b-a-M b-4)^2/2+5.60 ≤ K b-K a ∧
    (2 ≤ b-a-M b → (b-a)^2/2-(b-a)*M b+(M b)^2+1.60 ≤ K b-K a)
  refine ⟨?_,?_,?_⟩
  · linarith only [hpre.1,hlast (a+3) (by linarith only [hs',hh])]
  · linarith only [hpre.2,hlast (a+4) (by linarith only [hs',hh])]
  intro h2
  let z := a+2*((b-a)-M b)
  have haz : a+4 ≤ z := by unfold z;linarith only [h2]
  have hzb : z ≤ b := by unfold z;linear_combination ha + 2*hb
  have h1 : (z-a)^2/4-4 ≤ K z-K (a+4) := by
    have hh := hs.curve10_ref_integrate (show 0 ≤ a+4 by linarith only [ha])
      haz (c:=0) (d:=1/2) (fun t _ => by linarith only [hs.half_gap t])
    change 0*(z-(a+4))+1/2*(z^2-(a+4)^2)/2 ≤ K z-K (a+4) at hh
    linear_combination hh + (1/2)*mul_nonneg ha (sub_nonneg.mpr haz)
  have h3 := hlast z hzb
  unfold z at h1 h3
  linarith only [hpre.2,h1,h3]

end Selection
