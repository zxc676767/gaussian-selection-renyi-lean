import Run18BulkTest
import Run18BulkUpper

/-! A scalar test in the dimension and order. No maximizing law
or entropy level appears in the hypotheses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem bulk18_finite {n : ℕ} [NeZero n] {a D t : ℝ} (hn : 2 < n)
    (ha : 1 < a) (ht : a ≤ 2) (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1))
    (hc : Bulk18Test (barrier18K (n-1)) a (bulk18Budget D)
      ((1/(n:ℝ))^(a-1)/exp (-bulk18Budget D)) (exp (-bulk18Budget D)) t) :
    ray18Tau n ≤ a ∧ ∀ h ∈ Ioo 0 (log n), ∀ u : Fin n → ℝ,
      Orbit11Opt true a h u → rankUpper u :=
  ⟨bulk18_all hn ha ht hd hD le_rfl hc.test,
    fun _ hh _ hm => bulk18_upper hn ha ht hh hm hd hD le_rfl hc.test⟩

end Selection
