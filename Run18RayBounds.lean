import Run18RayWitness
import Run18RayOrder
import Bound11Global
import Run18ValueMax

/-! The first nontrivial dimension attains the simultaneous
threshold. In every larger dimension the endpoint lies lower. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem ray18_three : ray18Tau 3 = triadOrder := by
  refine le_antisymm (ray18_bounds 3).2 (le_of_not_gt ?_)
  intro h
  obtain ⟨a,ha,ht⟩ := ray18_earlier h
  have hl : bound11Floor a < log 3 := by
    rw [bound11Floor]
    exact sub_lt_self _ (div_pos (sq_pos_of_pos (sub_pos.mpr ht)) (by norm_num))
  have hu : 0 < log (3:ℝ) := log_pos (by norm_num)
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hu hl)
  have hh : y ∈ Ioo 0 (log (↑(3:ℕ):ℝ)) := by
    norm_num only [Nat.cast_ofNat]
    exact ⟨(max_lt_iff.mp hy).1,hy'⟩
  obtain ⟨p,hp,hQ⟩ := ha.2 y hh
  have hm := bound11_max_shape ha.1 ht (max_lt_iff.mp hy).2.le hp.1 hp.2.1 hp.2.2
  obtain ⟨i,j,k,hj,hji,hk,hne,_⟩ := ray18_labels (by decide : 2 < 3) hQ
  exact (smallEnd_no_repeat hm).2 j k i hj hne hk.symm hji

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem ray18_four (hn : 4 ≤ n) : ray18Tau n ≤ 1.23 :=
  (ray18_iff (by omega : 1 < n) (by norm_num : (1:ℝ) < 1.23)).mp
    (ray18_sufficient (by norm_num) (Or.inr (Or.inr ⟨by omega,le_rfl⟩)))

theorem ray18_high (hn : 1 < n) (ha : 1 < a) (hd : 0.92 ≤ (a-1)^2 * log n) :
    ray18Tau n ≤ a := by
  apply (ray18_iff hn ha).mp
  intro x hx
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hx)
  exact ⟨p,hp,value18_pattern hn (poly18_all ha hd x hx) p hp⟩

end Selection
