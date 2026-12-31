import Triad11Mean

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {β Λ x y p q : ℝ} {G D E : ℝ → ℝ}

/-- Pointwise quadratic obstruction arising at a strictly internal price. -/
theorem triad11_squeeze (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hΛ : 0 < Λ)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hd : ∀ z ∈ Ioo (-x) y, HasDerivAt G (D z) z)
    (he : ∀ z ∈ Ioo (-x) y, HasDerivAt D (E z) z)
    (ht : Triad11Tilt x y (exp (-((1-β)*p))) (exp ((1-β)*q)) G) :
    ∃ z ∈ Ioo (-x) y, ∃ d ∈ Ioo (0:ℝ) (Λ*triad11L β Λ z),
      (1-β)*(G z+2*d*D z)+d^2*E z ≤ 0 := by
  obtain ⟨c,k,hk,hl,hr,h⟩ := ht
  let A := fun z => c+k*z
  have ha (z : ℝ) : HasDerivAt A k z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul k).const_add c)
  have hz (z) (h : z ∈ Icc (-x) y) : A z ∈ Ioo (-x) y := by
    unfold A
    exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_left h.1 hk.1.le],
      by linarith only [hr,mul_le_mul_of_nonneg_left h.2 hk.1.le]⟩
  let W := triad11W β Λ
  let V := triad11WD β Λ
  let B := fun z => Λ*triad11L β Λ z
  let F := fun z => W z*G (A z)
  let F' := fun z => V z*G (A z)+W z*(D (A z)*k)
  let F'' := fun z => W z/(B z)^2*
    ((1-β)*(G (A z)+2*(k*B z)*D (A z))+(k*B z)^2*E (A z))
  have hl' (z) (h : z ∈ Icc (-x) y) : 0 < triad11L β Λ z :=
    (triad11_range hb hΛ hx' hy' h).1
  have hF (z) (h : z ∈ Icc (-x) y) : HasDerivAt F (F' z) z :=
    (triad11_WD hb hΛ (hl' z h)).mul ((hd _ (hz z h)).comp z (ha z))
  have hF' (z) (h : z ∈ Icc (-x) y) : HasDerivAt F' (F'' z) z := by
    have h1 := (triad11_WE hb hΛ (hl' z h)).mul ((hd _ (hz z h)).comp z (ha z))
    have h2 := (triad11_WD hb hΛ (hl' z h)).mul
      (((he _ (hz z h)).comp z (ha z)).mul_const k)
    convert h1.add h2 using 1
    unfold F'' W B
    dsimp only [Function.comp_apply,triad11WD]
    have hp := hl' z h
    field_simp
    ring
  have hc : x*F y + y*F (-x) ≤ (x+y)*F 0 := by
    obtain ⟨tl,t0,tr⟩ := triad11_end_T hb hΛ hx' hy'
    unfold F W triad11W A
    rw [tr,tl,t0,mul_zero,mul_zero,exp_zero,one_mul,add_zero,mul_neg,mul_neg,← sub_eq_add_neg,
      ← mul_assoc,← mul_assoc y]
    exact h
  obtain ⟨z,hz',hz''⟩ := triad11_negative hx hy hF hF' hc
  have hcl := Ioo_subset_Icc_self hz'
  have hB : 0 < B z := mul_pos hΛ (hl' z hcl)
  refine ⟨A z,hz z hcl,k*B z,⟨mul_pos hk.1 hB,?_⟩,?_⟩
  · have hR : 0 < Λ-β*y := by
      rw [hy']
      nlinarith only [mul_pos hΛ (exp_pos (-(β*q)))]
    change k*(Λ*triad11L β Λ z) < _
    unfold triad11L A
    rw [mul_sub Λ,mul_sub Λ,mul_div_cancel₀ _ hΛ.ne',mul_div_cancel₀ _ hΛ.ne']
    linarith only [mul_pos (sub_pos.mpr hk.2) hR,mul_lt_mul_of_pos_left hr hb]
  exact nonpos_of_mul_nonpos_right hz'' (div_pos (exp_pos _) (pow_pos hB 2))

end Selection
