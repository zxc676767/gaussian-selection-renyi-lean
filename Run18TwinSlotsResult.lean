import Run18TwinSlotsRay
import Run18TwinAnchorResult

/-! Distinct feasible support costs can coincide only finitely often above any positive entropy floor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

theorem twinslots18_larger (ha : 1 < α) (hj : m < j) (hu : h ≤ log ((m+1:ℕ):ℝ)) :
    list12Cost α h (j+1) = twincompare18Q j α h := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have he := hu.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hj))
  have ht := he.trans_lt (Real.log_lt_log hp (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
  rw [gaussian15_cost ha,list12Endpoints,if_neg ht.ne,Nat.add_sub_cancel,if_neg (not_lt.mpr he)]
  rfl

theorem twinslots18_result (ha : 1 < α) (hm : 0 < m) (hj : m < j) (hb : 0 < b) :
    {h ∈ Icc b (log ((m+1:ℕ):ℝ)) | list12Cost α h (m+1) = list12Cost α h (j+1)}.Finite := by
  apply ((twinanchor18_finite ha hm hj hb).insert (log ((m+1:ℕ):ℝ))).subset
  rintro h ⟨⟨hl,hu⟩,he⟩
  rcases hu.eq_or_lt with ht|ht
  · exact Or.inl ht
  right
  obtain ⟨d,hd,hw⟩ := twinslots18_branch ha hm (hb.trans_le hl) ht
  refine ⟨d,⟨hd.symm ▸ hl,?_⟩,hd⟩
  rw [twincompare18D,hd,hw,he,twinslots18_larger ha hj ht.le,sub_self]

end Selection
