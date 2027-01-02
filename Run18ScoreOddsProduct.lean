import Run18ScoreOddsMills

/-! An explicit pointwise bound on the effect of deleting all contestants other than the two leaders. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem scoreodds18_prod (v : Fin n → ℝ) (s : Finset (Fin n)) (t y : ℝ)
    (hb : ∀ k ∈ s, v k ≤ y) :
    1 - (∏ k ∈ s, gaussianPhi (t+y-v k)) ≤ (s.card : ℝ)*exp (2-2*t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hh := scoreodds18_loss (show t ≤ t+y-v k by
      linarith only [hb k (Finset.mem_insert_self k s)])
    have hs := ih (fun l hl => hb l (Finset.mem_insert_of_mem hl))
    have hw : (∏ l ∈ s, gaussianPhi (t+y-v l)) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)
    rw [Finset.prod_insert hk,Finset.card_insert_of_not_mem hk,Nat.cast_add,Nat.cast_one]
    have he := mul_le_of_le_one_right (sub_nonneg.mpr (gaussianPhi_le_one (t+y-v k))) hw
    linarith only [hh,hs,he]

theorem PriceSolution.scoreodds18_rest (hs : PriceSolution a h p v) (ha : 1 < a)
    (hj : 0 < p j) (ho : ∀ k, k ≠ i → p k ≤ p j) (t : ℝ) :
    1-restWeight p v j i (t+v j) ≤ (n:ℝ)*exp (2-2*t) := by
  let s := ((positiveSupport p).erase j).erase i
  have hv (k : Fin n) (hk : k ∈ s) : v k ≤ v j := by
    have hp := mem_positiveSupport.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
    obtain ⟨T,η,ht,hc⟩ := hs.price
    rw [(hc k hp).2,(hc j hj).2]
    have hb := Real.rpow_le_rpow hp.le (ho k (Finset.mem_erase.mp hk).1)
      (sub_nonneg.mpr ha.le)
    exact add_le_add_left (mul_le_mul_of_nonneg_left hb ht.le) _
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  exact (scoreodds18_prod v s t (v j) hv).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (exp_pos _).le)

end Selection
