import Run18ValleyScalar

/-! The uniform bound is the countable infimum of directly
specified integral expressions. No positive lower estimate is assumed. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


theorem valley18_uniform : terminal18B = ⨅ j : ℕ, valley18Quota (j+2) := by
  have h := (valley18_condition terminal18_global.1.1.1).mp le_rfl
  have hb : BddBelow (range (fun j : ℕ => valley18Quota (j+2))) := by
    refine ⟨terminal18B,?_⟩
    rintro _ ⟨j,rfl⟩
    exact h _ (by omega)
  have hl : terminal18B ≤ ⨅ j : ℕ, valley18Quota (j+2) :=
    le_ciInf (fun _ => h _ (by omega))
  apply le_antisymm hl
  apply (valley18_condition (terminal18_global.1.1.1.trans hl)).mpr
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  exact ciInf_le hb j

theorem valley18_prefix {n : ℕ} {t : ℝ} (ht : t ≤ 1) :
    (∀ b ∈ Ioo 0 t, ∀ i ∈ Icc 2 n, Terminal18Good i b) ↔
      ∀ i ∈ Icc 2 n, t ≤ valley18Quota i := by
  constructor
  · intro h i hi
    apply (valley18_diagram hi.1 ht).mpr
    apply (anchor18_diagram hi.1).mp
    rintro a ⟨h₁,h₂⟩
    have hb := sub_pos.mpr h₁
    rw [← show 1+(a-1) = a by ring]
    exact (anchor18_prefix hb).mp (h (a-1) ⟨hb,by linarith only [h₂]⟩) i hi
  rintro h b ⟨hb,hb'⟩
  apply (anchor18_prefix hb).mpr
  intro i hi
  have he := (valley18_diagram hi.1 ht).mp (h i hi)
  exact (anchor18_diagram hi.1).mpr he (1+b)
    ⟨by linarith only [hb],by linarith only [hb']⟩

end Selection
