import ConePrefix
import ConeGeometry
import ConeMass
import TriadFinal

noncomputable section
open Real Set
namespace Selection

theorem cone_normalized {p q b y : ℝ} (hb : 0 < b) (hp : p ≤ 0.16) (hq : 16 ≤ q)
    (he : b*exp p+b+b*exp (-q) = 1) (hc : b*exp (-q) ≤ exp (-(y^2)/3) * (1/3)) :
    y^2/3 ≤ q := by
  have h1 : exp p ≤ 3/2 := by
    rw [← log_le_log_iff (exp_pos _) (by norm_num),log_exp]
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3/2)⁻¹)
    rw [log_inv] at hl
    linarith
  have h2 : exp (-q) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp q])
  have hl : 1/3 ≤ b := by
    linarith [mul_le_mul_of_nonneg_left h1 hb.le,mul_le_mul_of_nonneg_left h2 hb.le]
  have hh : exp (-q) ≤ exp (-(y^2)/3) := by
    linarith only [hc,mul_le_mul_of_nonneg_right hl (exp_pos (-q)).le]
  linarith [exp_le_exp.mp hh]

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ} {i j : Fin n}
  {p q x y b S V : ℝ}

theorem cone_labels (hs : PriceSolution α h u c)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hn : (positiveSupport u).card = 3)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1))
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (hb : 0 < b) (hx : 0 < x) (hx' : x ≤ 0.1) (hy : 0 < y) (hq : 16 ≤ q)
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b ∧
      deriv (gaussianJ u c) (c k) = u k*S)
    (h3 : u j = b*exp (-q) ∧ deriv (gaussianJ u c) (c j) = u j*V)
    (hM : 5 ≤ gaussianM u c (x+y)) :
    0.39*x ≤ p ∧ p ≤ 1.31*x ∧ S*x ≤ p+x^2/2 ∧ 2.5*y ≤ q ∧ y*V ≤ 2*q := by
  have hij : i ≠ j := by intro h; subst j;linarith
  have hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = 1 := by
    have hg := grouped_diagonal hi hj hij (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hn] at hg
    norm_num at hg
    linarith
  have hpos : 0 < ((middleLabels (positiveSupport u) i j).card : ℝ) := by linarith
  obtain ⟨k,hk⟩ := Finset.card_pos.mp
    (show 0 < (middleLabels (positiveSupport u) i j).card by exact_mod_cast hpos)
  obtain ⟨hk0,hk1⟩ := h2 k hk
  simp only [middleLabels,Finset.mem_erase] at hk
  have hck : c k = -x := by rw [hc k hk.2.2,hk0,hc1]
  have hi' := mem_positiveSupport.mp hi
  have hj' := mem_positiveSupport.mp hj
  have hk' := mem_positiveSupport.mp hk.2.2
  have hd := hs.mass k hk'
  have hp : logGap (gaussianJ u c) x = p := by
    have hh := hs.mass i hi'
    rw [hc0,h1] at hh
    rw [hck,hk0] at hd
    rw [logGap,← hh,← hd,mul_div_cancel_left₀ _ hb.ne',log_exp]
  have hS : gaussianM u c x = S := by
    rw [gaussianM,← hck,← hd,hk1,mul_div_cancel_left₀ _ hk'.ne']
  have hV : gaussianM u c (x+y) = V := by
    rw [gaussianM,← hc2,← hs.mass j hj',h3.2,mul_div_cancel_left₀ _ hj'.ne']
  have he := single_endpoint_gap hs hj hcard (by norm_num) hb hc hc1 hc2
    (fun k hk => (h2 k hk).1) h3.1
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hv' := fun l (hl : 0 < u l) => (hv l hl).1
  have hcap := triad_score_cap hs.law hn hv'
  obtain ⟨hl,hu⟩ := cone_first hs.law c hx
  have hm : gaussianM u c x ≤ 1.6 := by
    have hg : gaussianM u c x - x ≤ gaussianM u c 0 - 0 :=
      (gaussianM_difference hs.law c).antitone hx.le
    linarith
  have hpu : p ≤ 0.16 := by linarith [mul_le_mul_of_nonneg_right hm hx.le]
  have hsum := grouped_diagonal hi hj hij u (b*exp p) b (b*exp (-q)) h1 (fun l h => (h2 l h).1) h3.1
  rw [sum_positiveSupport hs.law,hcard,one_mul] at hsum
  have hcone := cone_mass hs.law hi' hj' hk' hij hk.2.1.symm hk.1.symm hy.le
    (by linarith : c j + y ≤ c i) (by linarith : c j + y ≤ c k)
  rw [← hs.mass j hj',h3.1] at hcone
  have hg := cone_normalized hb hpu hq hsum.symm hcone
  obtain ⟨hA,hB,hC⟩ := cone_geometry hs.law hn hj' hx hx' hy hc2 hv' hM he hg
  rw [hp,hS] at hl
  rw [hp] at hA
  rw [hV] at hC
  exact ⟨(cone_lower hs.law hi' hk' hc0 hck hx hx').trans_eq hp,hA,hl,hB,hC⟩

end Selection
