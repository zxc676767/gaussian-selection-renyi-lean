import D16Tangent

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ} {i j k : Fin n}

/-- On three labels the vector (r,-1-r,1) spans the tangent space
of the two linearized constraints. Values off the support are irrelevant. -/
theorem d16_span (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) (hx : c k < c i) (d : Fin n → ℝ)
    (hd : ∑ l ∈ positiveSupport u, d l = 0)
    (he : ∑ l ∈ positiveSupport u, c l*d l = 0) :
    ∀ l ∈ positiveSupport u, d l = d j *
      blockStep u i j 1 ((c k-c j)/(c i-c k)) l := by
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hkj : k ≠ j := fun e => hjk.ne (congrArg u e.symm)
  have h := anchor11_support hj hjk hki hn
  rw [h,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hkj]),
    Finset.sum_singleton] at hd he
  have hd1 : d i = d j * ((c k-c j)/(c i-c k)) := by
    rw [←mul_div_assoc,eq_div_iff (sub_pos.mpr hx).ne']
    linear_combination he - c k * hd
  intro l hl
  rw [blockStep,if_pos hl]
  rw [h] at hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · simpa using hd1
  · simp only [if_neg hik.symm,if_neg hkj,div_one]
    linarith only [hd,hd1]
  simp [hij.symm]

theorem d16_one (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) (hx : c k < c i)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, c l = η + T * (u l)^(α-1))
    (hw : diagonalTest α T u c (blockStep u i j 1 ((c k-c j)/(c i-c k)))) :
    D16 α u c := by
  refine ⟨T,η,hT,hc,fun d hd he => ?_⟩
  have ht := d16_span hj hjk hki hn hx d hd he
  unfold diagonalTest at hw ⊢
  have hb := mul_nonneg (sq_nonneg (d j)) hw
  rw [Finset.mul_sum] at hb
  refine hb.trans_eq (Finset.sum_congr rfl ?_)
  intro l hl
  conv => rhs; rw [ht l hl]
  ring

end Selection