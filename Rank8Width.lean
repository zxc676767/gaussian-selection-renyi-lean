import Rank8Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace Selection
variable {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} {α h : ℝ}

theorem SameMasses.entropy_eq (h : SameMasses p q) (hp : Law p) (hq : Law q) (ha : 1 < α) :
    entropy α p = entropy α q := by
  have h0 : α ≠ 0 := by linarith
  obtain ⟨e,he⟩ := h
  have hs := e.sum_comp (fun j => q j ^ α)
  simp_rw [← he] at hs
  unfold entropy
  rw [rank_sum_attach hp (fun i => p i ^ α) (fun _ hz => by simp only [hz,Real.zero_rpow h0]),
      rank_sum_attach hq (fun j => q j ^ α) (fun _ hz => by simp only [hz,Real.zero_rpow h0]),hs]

variable [NeZero n] [NeZero m]

theorem SameMasses.le (h : SameMasses p q) (hp : Law p) (hq : Law q) :
    gaussianWidth p ≤ gaussianWidth q := by
  obtain ⟨e,he⟩ := h
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨s,hs⟩ := active_exists hq
  conv_rhs => rw [gaussianWidth,width_eq_faceInf (canonical_scores m).1 hq hs]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨w,rfl⟩
  let v := fun i => if hi : i ∈ positiveSupport p then w (e ⟨i,hi⟩) else 0
  have hv (i : ↥(positiveSupport p)) : v i = w (e i) := by
    simp [v,i.property]
  have hk (t : ℝ) : gaussianK p v t = gaussianK q w t := by
    have hu := e.prod_comp (fun j => gaussianPhi (t - w j))
    simp_rw [← hv] at hu
    unfold gaussianK
    rw [← Finset.prod_attach (positiveSupport p) (fun j => gaussianPhi (t - v j)),
      ← Finset.prod_attach (positiveSupport q) (fun j => gaussianPhi (t - w j))]
    exact hu
  have hsum := e.sum_comp (fun j => q j * w j)
  simp_rw [← hv,← he] at hsum
  refine (width_le_faceCost (canonical_scores n).1 hp hr v).trans_eq ?_
  unfold cost
  rw [rank_cost_dist hp hq hr hs hk,
    rank_sum_attach hp (fun i => p i * v i) (fun _ hz => by simp only [hz,zero_mul]),
    rank_sum_attach hq (fun j => q j * w j) (fun _ hz => by simp only [hz,zero_mul]),hsum]

theorem SameMasses.width_eq (h : SameMasses p q) (hp : Law p) (hq : Law q) :
    gaussianWidth p = gaussianWidth q :=
  le_antisymm (h.le hp hq) (h.symm.le hq hp)

end Selection
