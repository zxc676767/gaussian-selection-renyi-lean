import Run18PhaseOrderCompare
import Run18PhaseOrderTangent
import Run18PhaseSlopePath

/-! A strict two-point test. Both orders of the angles are allowed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}
open MeasureTheory

theorem phaseorder18_rise (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hf : 0 < (v-u)*(rootdirect18F k l m α h u - (v-u)*phaselow18Gap k l m α h u)) :
    orbit11Track k l m α h u < orbit11Track k l m α h v := by
  let d := orbit11Radius k l m α h u
  let e := orbit11Radius k l m α h v
  have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have T : Orbit11Shape k l m v := ⟨hk,hm,hv.1,hv.2⟩
  have hd : Orbit11Scale k l m α h u d := S.scale ha lo hi
  have he : Orbit11Scale k l m α h v e := T.scale ha lo hi
  obtain ⟨hc,hb,hb'⟩ := S.ordered hd.1
  obtain ⟨hC,hB,hB'⟩ := T.ordered he.1
  have ht := phaseorder18_tangent ha (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hl)
    (Nat.cast_pos.mpr hm) ((hc.trans hb).trans hb').le (hc.trans hb).le hc.le
    ((hC.trans hB).trans hB').le (hC.trans hB).le hC.le (S.total d) (T.total e)
    (hd.2.trans he.2.symm)
  have hp : 0 < (orbit11B k l m u d - orbit11B k l m v e) *
      (rootdirect18F k l m α h u - (v-u)*phaselow18Gap k l m α h u) := by
    rcases mul_pos_iff.mp hf with h|h
    · exact mul_pos (sub_pos.mpr (orbit11_path ha hl S T hd he (sub_pos.mp h.1)).2.1) h.2
    exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (orbit11_path ha hl T S he hd (sub_neg.mp h.1)).2.1) h.2
  rw [rootdirect18_eq ha hk hm lo hi hu] at hp
  rw [orbit11Track,orbit11Track,if_neg hm.ne',if_neg hm.ne',orbit11_direct_eq S ha lo hi,
    orbit11_direct_eq T ha lo hi]
  apply sub_pos.mp
  apply lt_of_lt_of_le _ (phaseorder18_compare S T hd.1 he.1)
  apply mul_pos he.1
  apply phaseorder18_gain ha (Nat.cast_pos.mpr hl) hc.le (hb.trans hb') ht
  dsimp only [orbit11Residual,phaselow18Gap,d] at hp ⊢
  linarith only [hp]

end Selection
