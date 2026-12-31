import Inter11Fifteen
import Inter11Offset
import Inter11Balance

noncomputable section
open Real Set Profiles
namespace Selection

theorem inter11_balanced_test {p q x y b β Λ : ℝ}
    (hp : 0 < p) (h5 : 5 ≤ q) (h6 : q ≤ 6)
    (hx : 0 < x) (h78 : x ≤ 0.78) (hy : 0 < y)
    (he : exp (3*q/4) ≤ 1+y/x*(2+q))
    (hb : 0 < β) (hb' : β ≤ 0.1) (h0 : 0 < b)
    (hn : b*exp p+b+b*exp (-q) = 1) (hh : b*exp p-b ≤ 0.566*x)
    (hcone : b*exp (-q) ≤ (0.4/1.5)^2*exp (3*1.5^2-2*1.5*(y+x/2)))
    (hL : 0 < Λ) (hx' : β*x = Λ*(exp (β*p)-1))
    (hy' : β*y = Λ*(1-exp (-(β*q)))) : False := by
  have h60 := inter11_balanced_offset hx h78 h5 h6 he h0 hn hh hcone
  obtain ⟨hl,hp'⟩ := inter11_cosh_pair hp h5 hx (by linarith only [h60]) hb hb' h0 hn hh
  have hyq : 3*y+1.5*x ≤ q+5.25 := by
    have ht := inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num)
    have hh' : (0.4/1.5)^2*exp 1.5 ≤ b := by
      rw [show (1.5:ℝ)=1+0.5 by norm_num,exp_add]
      have h1 : exp 0.5 ≤ 1.67 := by linarith only [ht]
      linarith only [hl,mul_le_mul exp_one_lt_d9.le h1 (exp_pos _).le (by norm_num)]
    have ha := (mul_le_mul_of_nonneg_right hh' (exp_pos (-q)).le).trans hcone
    rw [mul_assoc,← exp_add] at ha
    have hv := exp_le_exp.mp (le_of_mul_le_mul_left ha (by norm_num))
    linarith only [hv]
  have hq : 0 < q := by linarith only [h5]
  have hP : (1.145+0.16*x)*y ≤ (1.145*(q+5.25)+0.1*(q-5))/3 := by
    linarith only [hx,h5,sq_nonneg x,mul_le_mul_of_nonneg_right h60 (sub_nonneg.mpr h5),
      mul_le_mul_of_nonneg_left hyq (show 0 ≤ 1.145+0.16*x by positivity)]
  have hz := (hP.trans_lt (inter11_balanced_lower h5 h6)).trans_le (inter11_chord_lower hb hb' hq)
  have h1 : 1 ≤ Λ*(1.145+0.16*x) := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hx)
    linarith only [mul_le_mul_of_nonneg_left hp' hL.le,hx']
  have hh' := (lt_div_iff₀ hb).mp hz
  linarith only [mul_lt_mul_of_pos_left hh' hL,hy',mul_le_mul_of_nonneg_right h1 (mul_pos hb hy).le]

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 1400000 in
theorem PriceSolution.inter11_five (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k/u j) < 5 := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg u e)
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  obtain ⟨htop,hv⟩ := hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  obtain ⟨_,hwin⟩ := hs.inter11_regular_triad ha (by linarith only [hu]) hj hjk hki hm hmin
  have h6 := hs.inter11_six ha hu hj hjk hki hm hmin
  by_contra! h5
  have hN := hwin.1
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,_,_,_,_,hyq,_,_,_,Λ,hL,hx',hy',_⟩ := hv
  change 0 < x at hx
  change 0 < y at hy
  have h78 := (inter11_offset15 hx hy h5 h6 hyq hwin.2.2.2.2.2.1).1
  have hck : c k = -x := (neg_neg _).symm
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have hcount : ((middleLabels (positiveSupport u) i j).card:ℝ) = 1 := by
    have hg := grouped_diagonal hi' hj' hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
    norm_num at hg
    linarith only [hg]
  have hn := grouped_diagonal hi' hj' hne u (u k*exp p) (u k) (u k*exp (-q)) h1 h2 h3
  rw [sum_positiveSupport hs.law,hcount,one_mul] at hn
  have hcone := inter11_balanced_cone hs.law hi hj hk hne hik hjk'
    (by unfold x y;linarith only [htop] : 2*(c j+(y+x/2)) = c i+c k)
    (by norm_num : (0:ℝ)<1.5)
  rw [← hs.mass j hj,h3] at hcone
  have hb : u k*exp p-u k ≤ 0.566*x := by
    have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
    rw [←hs.mass i hi,←hs.mass k hk,h1,htop,hck,zero_sub,neg_neg] at hh
    exact hh
  exact inter11_balanced_test hp h5 h6.le hx h78 hy hwin.2.2.2.2.2.1 (sub_pos.mpr ha)
    (by linarith only [hu]) hk hn.symm hb hcone hL hx' hy'

end Selection
