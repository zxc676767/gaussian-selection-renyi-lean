import Run18RayWitness
import Run18RayOrder

/-! Every one-leader law in dimension at least three supplies
a positive obstruction, even for local optimality on its face. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

theorem ray18_test (hn : 2 < n) (hp : Law p) (ht : TwoPattern p 1 (n-1)) :
    ∃ d : ℝ, 0 < d ∧ 1+d ≤ ray18Tau n ∧ ∀ a : ℝ, 1 < a →
      IsLocalMaxOn gaussianWidth (full10Face a (entropy a p) p) p → d ≤ a-1 := by
  have h₁ : 1 < n := by omega
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hr : Peak18Range n 2 := Or.inr (Or.inl (by linarith only [triad_interval.2]))
  have ho := (peak18_iff h₂ (ray18_interior h₁ h₂ hp ht) hr p).mpr ⟨hp,rfl,ht⟩
  have hm := ray18_local ho
  obtain ⟨v,hv⟩ := full10_face_solution h₂ hp rfl (full10_local_stationary h₂ hp (Or.inr hm))
  obtain ⟨d,hd,hu⟩ := ray18_fixed hn ht hv
  refine ⟨d,hd,?_,hu⟩
  apply le_csInf (show (ray18Orders n).Nonempty from ⟨_,ray18_top n⟩)
  intro a ha
  have hh := (ray18_valid h₁ ha.1).mpr ha.2 p hp ht
  have h := hu a ha.1 (ray18_local ((orbit12_dual ha.1).mp hh).2)
  linarith only [h]

theorem ray18_positive (hn : 2 < n) : 1 < ray18Tau n := by
  have hh : log 2 ∈ Ioo (0:ℝ) (log n) :=
    ⟨log_pos (by norm_num),log_lt_log (by norm_num) (by exact_mod_cast hn)⟩
  obtain ⟨_,hp,_,ht⟩ := ray18_realize (by norm_num : (1:ℝ) < 2) hh
  obtain ⟨_,hd,he,_⟩ := ray18_test hn hp ht
  exact (lt_add_of_pos_right 1 hd).trans_le he

end Selection
