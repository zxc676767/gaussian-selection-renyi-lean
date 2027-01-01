import Run18FloorNecessary

/-! Splitting at the intersection of the two affine bounds for the
score avoids any differentiability assumptions on their maximum. -/
noncomputable section
open Real SharpGap
namespace Selection
variable {n : ℕ} {a b h t : ℝ} {p v : Fin n → ℝ} {i j : Fin n}

theorem dagger18_identity (hp : Law p) (v : Fin n → ℝ) (hab : b ≤ a) :
    secRate (gaussianJ p v) a b*(a-b) = log (gaussianJ p v a)-log (gaussianJ p v b) := by
  rcases hab.eq_or_lt with he|he
  · rw [he,sub_self,mul_zero,sub_self]
  rw [secRate,if_neg he.ne,div_mul_cancel₀ _ (sub_pos.mpr he).ne',
    log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne']

theorem PriceSolution.dagger18_rate (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hji : v j < v i) (hl : gaussianM p v (-v j) ≤ v i-v j) :
    let x := v i-v j
    let S := gaussianM p v (-v j)
    (S^2+(x-S)^2)/2 ≤ secRate (gaussianJ p v) (v i) (v j)*x := by
  let S := gaussianM p v (-v j)
  let t := v j+2*S-(v i-v j)
  obtain ⟨_,_,_,hp⟩ := hs.price
  have he : -v j/2 ≤ S := hs.half_gap _
  have h1 : v j ≤ t := by unfold t;linarith only [he,(hp i hi).1]
  have h2 : t ≤ v i := by unfold t S;linarith only [hl]
  have h3 : S ≤ secRate (gaussianJ p v) t (v j)+(t-v j)/2 := by
    simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v h1).1
  have hl' := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr h1)
  have hr' := mul_le_mul_of_nonneg_right (hs.rank_rate hi h2).1 (sub_nonneg.mpr h2)
  rw [add_mul,dagger18_identity hs.law v h1] at hl'
  rw [dagger18_identity hs.law v h2] at hr'
  dsimp only
  rw [dagger18_identity hs.law v hji.le]
  unfold t S at hl' hr'
  linarith only [hl',hr']

end Selection
