import Run18RootRowsLeft
import Run18RootRowsRight
import Run18RootLowResult

/-! The largest two multiplicities give an entropy threshold for finiteness in every ordering. The result includes equality and every row having a singleton. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootrows18_many (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) :
    rootrows18Many l k m α h ∧ rootrows18Many k m l α h ∧
    rootrows18Many l m k α h ∧ rootrows18Many m k l α h ∧ rootrows18Many m l k α h := by
  have a := rootrows18_left ha hk hl hm hi
  have b := rootrows18_right ha hk hl hm hi
  have c := rootrows18_right ha hl hk hm a
  exact ⟨a,b,c,rootrows18_left ha hk hm hl b,rootrows18_left ha hl hm hk c⟩

theorem rootrows18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hh : h ≤ log ↑(k+l+m - min k (min l m) : ℕ)) :
    {u : ℝ | Orbit11Root k l m α h u}.Finite := by
  by_contra hi
  change rootrows18Many k l m α h at hi
  obtain ⟨_,hb,hc,_,_⟩ := rootrows18_many ha hk hl hm hi
  rcases le_or_gt k (min l m) with he|he
  · rw [show k+l+m - min k (min l m) = l+m by omega] at hh
    exact hc (rootlow18_result ha hm hh)
  rcases le_or_gt l m with he'|he'
  · rw [show k+l+m - min k (min l m) = k+m by omega] at hh
    exact hb (rootlow18_result ha hm hh)
  rw [show k+l+m - min k (min l m) = k+l by omega] at hh
  exact hi (rootlow18_result ha hl hh)

end Selection
