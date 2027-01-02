import Run18OrderHitSquare
import Run18OrderAreaResult

/-! Positive order increments give a closed zero test on a compact box. Its projection is compact and the event region is Borel. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

theorem orderhit18_cont {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {q : T} {X Y U B : T → ℝ} (hx : ContinuousAt X q) (hy : ContinuousAt Y q)
    (hu : ContinuousAt U q) (hb : ContinuousAt B q) (hp : 0 < B q) (i j : ℕ) :
    ContinuousAt (fun t => orderhit18W n i j (X t) (Y t) (U t) (B t)) q := by
  have hc : ContinuousAt (fun t => ordersides18P (X t) (Y t) (U t)) q := by
    unfold ordersides18P
    fun_prop
  exact hc.add ((orderarea18_result hb hp hx hu i).add (orderarea18_result hb hp hu hy j))

theorem orderhit18_compact (ha : 0 < a) (i j : ℕ) (c : ℝ) :
    IsCompact (orderhit18Cell n i j a c) := by
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p => orderhit18W n i j p.1.1 p.1.2 p.2.1 p.2.2
  have hk : IsCompact (orderhit18Box n a c) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hf : ContinuousOn f (orderhit18Box n a c) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    unfold f
    exact orderhit18_cont (q:=p) (X:=fun p => p.1.1) (Y:=fun p => p.1.2)
      (U:=fun p => p.2.1) (B:=fun p => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (ha.trans_le hp.2.2.1) i j
  have hs : IsClosed {p ∈ orderhit18Box n a c | f p ≤ 0} :=
    hk.isClosed.isClosed_le hf continuousOn_const
  exact (hk.of_isClosed_subset hs (fun _ h => h.1)).image continuous_fst

theorem orderhit18_meas (ha : 0 < a) (E : Set (ℕ × ℕ)) (c : ℝ) :
    MeasurableSet (orderhit18Region n E a c) := by
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < log n} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  exact ho.measurableSet.inter (MeasurableSet.biUnion (orderhit18_pairs n E).countable
    fun ij _ => (orderhit18_compact (n:=n) ha ij.1 ij.2 c).measurableSet)

end Selection
