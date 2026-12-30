import RegTriad
import TriadLarge

/-! A compact alternative for singleton middle masses and a strictly
interior obstruction for repeated middle masses. -/
noncomputable section
open Set Real
namespace Selection

theorem reg_cone_log {x y q : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hsmall : 0.005 ≤ x) (hquad : y^2 ≤ 4*q)
    (he : exp (3*q/4) ≤ 1+y/x*(2+q)) (h16 : 16 ≤ q) : False := by
  have hq0 : 0 ≤ q := by linarith only [h16]
  have hq2 := mul_le_mul_of_nonneg_right h16 hq0
  have hy' : y ≤ q/2 := by
    by_contra! h
    linarith only [hquad,hq2,mul_pos (sub_pos.mpr h) (show 0 < y+q/2 by positivity)]
  have hr : y/x ≤ 100*q := by
    rw [div_le_iff₀ hx0]
    linarith only [hy',mul_le_mul_of_nonneg_left (hsmall) hq0]
  linarith only [he,triad_exp_tail h16,h16,hq2,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ 2+q by positivity)]

theorem reg_cone_span {y q : ℝ} (hquad : y^2 ≤ 4*q) (hq : q < 16) : y < 8 := by
  by_contra! hbad
  linarith only [hquad,hq,pow_le_pow_left₀ (by norm_num) hbad 2]

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem PriceSolution.reg_obstruction (hs : PriceSolution α h u c)
    (ha : 1 < α) (hah : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let N := (positiveSupport u).card
    let p := log (u i / u k)
    let q := log (u k / u j)
    let x := -c k
    let y := c k-c j
    regFailure u c (α-1) (-c j) ∨
      (N = 3 ∧ p < 2 ∧ x < 16/9 ∧ q < 16 ∧ y < 8 ∧
        exp (3*q/4) ≤ 1+y/x*(2+q) ∧ (q < 9 ∨ x < 0.1)) := by
  intro N p q x y
  obtain ⟨_,hhi,hres⟩ := hs.reg_face ha hah hj hjk hki hm hmin
  rcases hres with h|⟨hn,hp,hx,he,hwin⟩
  · exact Or.inl h
  right
  have hk := hj.trans hjk
  have hx0 : 0 < x := by
    unfold x
    obtain ⟨_,_,_,hc⟩ := hs.price
    linarith only [hs.ordered ha hk hki,(hc i (hk.trans hki)).1]
  have hy0 : 0 < y := sub_pos.mpr (hs.ordered ha hj hjk)
  have hgap : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q := by
    have hsum : x+y = -c j := by unfold x y; ring
    have hck : -x = c k := neg_neg _
    rw [hsum,logGap,logGap,neg_neg,hck]
    rw [← hs.mass j hj,← hs.mass k hk,log_div (gaussianJ_pos hs.law c _).ne' hj.ne',
      log_div (gaussianJ_pos hs.law c _).ne' hk.ne']
    unfold q
    rw [log_div hk.ne' hj.ne']
    ring
  have hquad := score_gap_quadratic hs hx0 hy0 hgap
  have hq : q < 16 := by
    by_cases hal : 1.1 ≤ α
    · exact (hhi hal).2.1 hn
    by_cases hsmall : x ≤ 0.005
    · exact hs.reg_micro ha (le_of_not_ge hal) hj hjk hki hm hn hsmall hmin
    by_contra! h16
    exact reg_cone_log hx0 hy0 (le_of_not_ge hsmall) hquad he h16
  exact ⟨hn,hp,hx,hq,reg_cone_span hquad hq,he,hwin⟩

theorem PriceSolution.reg_regular (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (hah : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hw : 4 ≤ (positiveSupport u).card ∨ 2 ≤ log (u i / u k) ∨
      16/9 ≤ -c k ∨ 16 ≤ log (u k / u j) ∨ (9 ≤ log (u k / u j) ∧ 0.1 ≤ -c k))
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let M := gaussianM u c
    let J := gaussianJ u c
    ∃ s ∈ Ioo 0 (-c j), s < 10 ∧ (M s < 5 ∨ 5/4 < M s-s) ∧
      regMargin M (α-1) s ≤ 0 ∧
      J (-s)*(((M s)^2-deriv M s)*((M s)^2-2*deriv M s) +
        ((α-1)*(M s)^2-deriv M s)^2) < M s*shortThirdCap u c (-s) := by
  intro M J
  have ha : 1 < α := by linarith only [hal]
  obtain ⟨_,hhi,_⟩ := hs.reg_face ha hah hj hjk hki hm hmin
  obtain ⟨_,_,hspan,hend⟩ := hhi hal
  rcases hs.reg_obstruction ha hah hj hjk hki hm hmin with h|⟨hN,hp,hx,hq,_,_,hwin⟩
  · obtain ⟨s,hsi,hmargin,hcut⟩ := h
    refine ⟨s,hsi,hsi.2.trans hspan,?_,hmargin,hcut⟩
    rcases hend with ht|ht
    · exact Or.inl ((gaussianM_increasing hs.law c hsi.2).trans ht)
    exact Or.inr (ht.trans (gaussianM_difference hs.law c hsi.2))
  rcases hw with hn|hp'|hx'|hq'|⟨hq',hx'⟩
  · omega
  · exact False.elim (not_le_of_gt hp hp')
  · exact False.elim (not_le_of_gt hx hx')
  · exact False.elim (not_le_of_gt hq hq')
  exact False.elim (hwin.elim (fun h => not_le_of_gt h hq') (fun h => not_le_of_gt h hx'))

end Selection
