import Run18BulkFloor

/-! Two estimates on the top secant, including equal top offsets. -/
noncomputable section
open Real SharpGap Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {a h : ℝ} {i j : Fin n}

theorem bulk18_low (hp : Law p) (v : Fin n → ℝ) {x y : ℝ} (hy : y ≤ x) :
    gaussianM p v (-x) ≤ secRate (gaussianJ p v) x y := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simp [gaussianM,secRate]
  let J := gaussianJ p v
  have hd (z : ℝ) : HasDerivAt (fun t => log (J t)) (deriv J z / J z) z :=
    (gaussianJ_differentiable hp v z).hasDerivAt.log (gaussianJ_pos hp v z).ne'
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => log (J t))
    (fun t => deriv J t / J t) h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hl := (gaussianM_increasing hp v).monotone (neg_le_neg hz.2.le)
  rw [secRate,if_neg h.ne,log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne']
  apply hl.trans
  simpa only [gaussianM,neg_neg,J] using he.le

theorem bulk18_secant (hp : Law p) (v : Fin n → ℝ) (x y : ℝ) :
    log (gaussianJ p v x) - log (gaussianJ p v y) =
      (x-y)*secRate (gaussianJ p v) x y := by
  by_cases h : y = x
  · subst y
    simp
  rw [secRate,if_neg h,log_div (gaussianJ_pos hp v _).ne' (gaussianJ_pos hp v _).ne',
    mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

theorem PriceSolution.bulk18_cost (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hv : v j ≤ v i)
    {r : ℝ} (hr : secRate (gaussianJ p v) (v i) (v j) ≤ r) :
    log (p i) - log (p j) ≤ 4*r^2 := by
  have he := hs.rank_rate hi hv
  have hn := (div_nonneg (sub_nonneg.mpr hv) (by norm_num : (0:ℝ) ≤ 4)).trans he.1
  rw [hs.mass i hi,hs.mass j hj,bulk18_secant hs.law]
  exact (mul_le_mul (by linarith only [he.1,hr] : v i-v j ≤ 4*r) hr hn
    (mul_nonneg (by norm_num) (hn.trans hr))).trans_eq (by ring)

end Selection
