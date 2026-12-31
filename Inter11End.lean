import Inter11Prefix
import Inter11Scalar
import Inter11Rate
import Curve10FinalData
import RegTriad
import TriadGeometry

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ}
  {p q x y Λ d m A : ℝ} {i j k : Fin n}

theorem inter11_factors (hm : m = 1 ∨ 2 ≤ m) (hd : 0 < d) (hq : 0 < q)
    (he : ∀ W, Inter11Factor (m+2) q W → d ≤ √W*A) :
    d ≤ 2*m*A ∧ (q ≤ 1 → d ≤ (1+0.6*q)*m*A) := by
  have hb := he _ (Or.inl rfl)
  have hA := pos_of_mul_pos_right (hd.trans_le hb) (sqrt_nonneg _)
  rcases hm with hm|hm
  · subst m
    constructor
    · refine hb.trans (mul_le_mul_of_nonneg_right ?_ hA.le)
      exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    intro h1
    refine (he _ (Or.inr ⟨by norm_num,h1,rfl⟩)).trans (mul_le_mul_of_nonneg_right ?_ hA.le)
    exact sqrt_le_iff.mpr ⟨by positivity, by linarith only [sq_nonneg q]⟩
  have hs : √(m+2) ≤ m := sqrt_le_iff.mpr ⟨by linarith only [hm],
    by linarith only [sq_nonneg (m-2),hm]⟩
  constructor
  · exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hs,hm]) hA.le)
  intro _
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ hA.le)
  linarith only [hs,mul_nonneg hq.le (show 0 ≤ m by linarith only [hm])]

theorem inter11_count (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hne : i ≠ j) (he : ((middleLabels (positiveSupport u) i j).card:ℝ) = m)
    (hm : 1 ≤ m) :
    ((positiveSupport u).card:ℝ) = m+2 ∧ (m = 1 ∨ 2 ≤ m) ∧
      (m = 1 → (positiveSupport u).card = 3) := by
  have hN : ((positiveSupport u).card:ℝ) = m+2 := by
    have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,he] at hg
    linarith only [hg]
  refine ⟨hN,?_,fun h1 => ?_⟩
  · subst m
    norm_cast at hm ⊢
    omega
  have e : ((positiveSupport u).card:ℝ) = 3 := by linarith only [hN,h1]
  exact_mod_cast e

theorem inter11_large_ratio (hu : Law u) (hj : 0 < u j) (hn : (positiveSupport u).card = 3)
    (hv : ∀ l, 0 < u l → c l ≤ 0)
    (hx : 0 < x) (hy : 0 < y) (hbot : c j = -(x+y))
    (hM : 5 ≤ gaussianM u c (x+y)) (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hy2 : y^2 ≤ 4*q) (hsmall : x ≤ 0.005 → q < 16) (hratio : 16 < y/x) :
    16 ≤ q ∧ y/x ≤ 100*q := by
  have hq : 16 ≤ q := by
    by_contra! hbad
    obtain ⟨hsum,hy',_⟩ := triad_geometry hu hn hj hx hy hbot (triad_score_cap hu hn hv)
      hM hr hbad.le
    linarith only [hsum,hy',(lt_div_iff₀ hx).mp hratio]
  have hx' : 0.005 < x := lt_of_not_ge (fun hh => not_lt.mpr hq (hsmall hh))
  refine ⟨hq,(div_le_iff₀ hx).mpr ?_⟩
  have hq0 : 0 < q := by linarith only [hq]
  have hy' : y ≤ q/2 := by
    by_contra! hh
    linarith only [hy2, pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_right hq hq0.le]
  linarith only [hy',mul_le_mul_of_nonneg_right hx'.le hq0.le]

variable [NeZero n]

set_option maxHeartbeats 2000000 in
theorem PriceSolution.inter11_endpoint (hs : PriceSolution α h u c)
    (ha : 1 < α) (hal : α ≤ 1.1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (hM : 5 ≤ gaussianM u c (-c j)) (ht : gaussianM u c (-c j)-(-c j) ≤ 5/4) :
    False := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  let m := ((middleLabels (positiveSupport u) i j).card:ℝ)
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨htop,hv⟩ := hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,hm1,hp0,_,hys,_,hy2,_,_,_,Λ,_,hx',hy',hleft,hD,_,hvar,_⟩ := hv
  change 0 < x at hx
  change 0 < y at hy
  change 1 ≤ m at hm1
  have hck : c k = -x := (neg_neg _).symm
  have hsum : x+y = -c j := by unfold x y; ring
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  rw [←hsum] at hM ht
  have hl : logGap (gaussianJ u c) x = p := by
    unfold logGap
    rw [←htop,←hck,←hs.mass i hi,←hs.mass k hk]
  have hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q := by
    rw [logGap,logGap,←hbot,←hck,←hs.mass j hj,←hs.mass k hk,
      log_div (gaussianJ_pos hs.law c _).ne' hj.ne',
      log_div (gaussianJ_pos hs.law c _).ne' hk.ne']
    unfold q
    rw [log_div hk.ne' hj.ne']
    ring
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have heq : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y) := by
    have hkp := hki.trans_le (hf.stationary i hi).2.1
    have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
      ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
    rw [hf.price_diff hk,hf.price_diff hj,hck,hbot,neg_neg,neg_neg] at he
    exact he
  obtain ⟨hN,hm2,hn3⟩ := inter11_count hi' hj' hne rfl hm1
  have hc := profile_fisher_cap hs.law hi' hj' hne hbot
  rw [hN] at hc
  have hNm : 1 ≤ m+2 := by linarith only [hm1]
  have hA := inter11_factors hm2 (sub_pos.mpr hD) hq (fun W hw =>
    hs.inter11_deficit ha hNm hw hx hy hp hq hM hl hr hx' hy' hD hc heq)
  have hB := inter11_top_defect (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) hleft
  have hprefix := hs.inter11_prefix ha hx hy hp0 hl hr hx' hy' hD
  have hpr := inter11_slope hs.law hx hy hl hys
  obtain ⟨ha',hgap⟩ := nonreg_gaussian_gap hs.law c hx hy hM ht hr
  have hbig (h1 : m = 1) := inter11_large_ratio hs.law hj (hn3 h1)
    (fun l h => (hf.price l h).1) hx hy hbot hM hr hy2
    (fun hh => hs.reg_micro ha hal hj hjk hki hm (hn3 h1) hh hmin)
  have hh := inter11_scalar (sub_pos.mpr ha) (by linarith only [hal]) hp hq hx hy
    (sub_pos.mpr hD) hm2 ha' hgap hpr hB hprefix hbig hA.1 hA.2
  exact (not_lt.mpr hvar) hh

end Selection
