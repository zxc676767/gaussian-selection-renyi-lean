import Run18MixFace
import Run18FloorSandwich

/-! The maximum over the other labels as an independent competitor. -/
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} [NeZero n] {i : Fin n} {r : Fin n → Fin n}

structure Rare18Erase (i : Fin n) (r : Fin n → Fin n) : Prop where
  omitI : ∀ j, r j ≠ i
  fix : ∀ j, j ≠ i → r j = j

omit [NeZero n] in
theorem rare18_erase (hn : 1 < n) (i : Fin n) : ∃ r, Rare18Erase i r := by
  have hc : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin];omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hc
  refine ⟨fun k => if k = i then j else k,?_,fun k hk => if_neg hk⟩
  intro k
  split_ifs with h
  · exact (Finset.mem_erase.mp hj).1
  exact h

theorem rare18_meas (r : Fin n → Fin n) (a : Fin n → ℝ) :
    Measurable (mix18Top r a) :=
  (measurable_offsetTop (fun j => a (r j))).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (r j))

theorem Rare18Erase.indep (s : Rare18Erase i r) (a : Fin n → ℝ) :
    IndepFun (fun x => x i) (mix18Top r a) (gaussianSpace n) := by
  have hd : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) := by simp
  have hi := (canonical_indep n).indepFun_finset _ _ hd (fun j => measurable_pi_apply j)
  have hm : Measurable (fun x : ↥(Finset.univ.erase i) → ℝ =>
      topValue (fun j => x ⟨r j,Finset.mem_erase.mpr
        ⟨s.omitI j,Finset.mem_univ _⟩⟩+a (r j))) :=
    (measurable_offsetTop (fun j => a (r j))).comp
      (measurable_pi_iff.mpr fun j => measurable_pi_apply
        (⟨r j,Finset.mem_erase.mpr ⟨s.omitI j,Finset.mem_univ _⟩⟩ : ↥(Finset.univ.erase i)))
  exact hi.comp (measurable_pi_apply
    (⟨i,Finset.mem_singleton_self _⟩ : ↥({i} : Finset (Fin n)))) hm

end Selection
