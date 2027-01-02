import Run18RecoverTailEndpoints

/-! Realize every conditional law at any entropy strictly between
zero and log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

theorem recovertail18_exists (hq : Law q) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    ∃ x ∈ Ioo (0:ℝ) (1/2), entropy a (recovertail18P q x) = h := by
  have hc : ContinuousOn (fun x => entropy a (recovertail18P q x)) (Icc 0 (1/2)) :=
    (entropy_continuousOn _ ha).comp (recovertail18_continuous q).continuousOn
      (fun _ hx => recovertail18_law hq hx)
  have h0 : entropy a (recovertail18P q 0) < h := (recovertail18_start q ha).trans_lt hh.1
  have h1 : h < entropy a (recovertail18P q (1/2)) := hh.2.trans_le (recovertail18_end hq ha)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) hc
    (show h ∈ Icc _ _ from ⟨h0.le,h1.le⟩)
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he⟩
  · intro h'
    subst x
    exact h0.ne he
  intro h'
  subst x
  exact h1.ne he.symm

end Selection
