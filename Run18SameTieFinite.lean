import Run18SameTieContact

/-! Finitely many entropy levels with more than one minimizing orbit. Distinct supports and distinct shapes at a fixed support are handled separately. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {i j : ℕ} {p q : Fin n → ℝ} [NeZero n]

theorem sametie18_finite (ha : 1 < α) :
    {h : ℝ | 0 < h ∧ (↑(fill15Keys n α h) : Set ℕ).Nontrivial}.Finite := by
  let K := {m : Fin (n+1) // 1 < m.val}
  let E (m : K) := {h ∈ Ioo (log m.val.val) (log (((m.val.val+1:ℕ):ℝ))) |
    orbit11Track 1 0 m.val.val α h (1/2) = orbit11Track m.val.val 0 1 α h (1/2)}
  have ho : (⋃ m : K, E m).Finite := Set.finite_iUnion fun m => samebranch18_levels ha m.property
  refine ((twinties18_result (n:=n) ha).union ho).subset ?_
  rintro h ⟨hh,i,hi,j,hj,hne⟩
  by_cases he : sametie18Size h i = sametie18Size h j
  · obtain ⟨hl,hr⟩ := sametie18_codes hne he hi hj
    obtain ⟨m,hm,hs⟩ := sametie18_contact ha hh hl hr
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨m,hm⟩,hs⟩)
  exact Or.inl ⟨hh,_,sametie18_size ha hi,_,sametie18_size ha hj,he⟩

end Selection
