import Inter11Binary
import Inter11Class
import Inter11Cone
import Inter11Tail

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 1400000 in
theorem PriceSolution.inter11_nine (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k/u j) < 9 := by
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
  by_contra! h9
  have hN := hwin.1
  have hx' : x < 0.1 := hwin.2.2.2.2.2.2.resolve_left (not_lt.mpr h9)
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,_,_,_,_,_,_,_,_,Λ,_,_,hy',_,hD,_⟩ := hv
  change 0 < x at hx
  change 0 < y at hy
  have hck : c k = -x := (neg_neg _).symm
  have hl : logGap (gaussianJ u c) x = p := by
    unfold logGap
    rw [←htop,←hck,←hs.mass i hi,←hs.mass k hk]
  have ht := (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).1
  obtain ⟨_,_,_,hc⟩ := hs.price
  have h0 : gaussianM u c 0 ≤ 1.28 := by
    refine (triad_score_cap_exact hs.law hN (v := c) (fun i hi => (hc i hi).1)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    linarith only [h]
  have hp : p ≤ 0.134 := by
    linarith only [ht,mul_le_mul h0 hx'.le hx.le (by norm_num),
      pow_le_pow_left₀ hx.le hx'.le 2]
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
  have hcone := inter11_cone hs.law hi hj hk hne hik hjk'
    (by unfold y;linarith only [hck,htop,hx] : c j + y ≤ c i)
    (by unfold y;linarith : c j+y ≤ c k) (by norm_num : (0:ℝ)<2)
  rw [← hs.mass j hj,h3] at hcone
  have hb : gaussianM u c x * u k ≤ 1/√π := by
    have heq : gaussianJ u c (-x) = u k := by rw [←hck,←hs.mass k hk]
    rw [gaussianM,heq,div_mul_cancel₀ _ hk.ne',←hck]
    exact inter11_binary_cap hs.law hi hk (hs.ordered ha hk hki)
  exact inter11_tail (sub_pos.mpr ha) (by linarith only [hu]) h9 hwin.2.2.2.1.le hp
    hk hy (gaussianM_pos hs.law c x) hn.symm hcone hb hD hy'

end Selection
