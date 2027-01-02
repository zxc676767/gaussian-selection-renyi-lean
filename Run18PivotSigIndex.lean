import Run18PivotSigForm
import Run18PivotCertBase
import Run18HermiteIdxIndex

/-! Positive and nonpositive subspaces certify the actual maximum dimension in the definition of the index. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem pivotsig18_greatest (A : Matrix (Fin n) (Fin n) ℝ)
    (hc : PivotCert18 (pivotsig18B A) m) :
    IsGreatest (hermiteidx18Dims A) m := by
  obtain ⟨⟨F,hF⟩,⟨E,hE⟩⟩ := hc
  simp only [pivotsig18_q] at hF hE
  refine ⟨⟨F,hF⟩,?_⟩
  rintro r ⟨G,hG⟩
  have hi : Function.Injective (E.comp G) := by
    apply (injective_iff_map_eq_zero (E.comp G)).mpr
    intro v hv
    by_contra h
    exact (hG v h).not_le (hE (G v) hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem pivotsig18_index (A : Matrix (Fin n) (Fin n) ℝ)
    (hc : PivotCert18 (pivotsig18B A) m) :
    hermiteidx18Pos A = m :=
  (pivotsig18_greatest A hc).csSup_eq

end Selection
