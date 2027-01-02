import Run18RootHighMinimum
import Run18RootHighStrict
import Run18RootEndsResult

/-! Above the last support entropy a singleton forbids an infinite stationary arc. The two endpoint values would coincide and a three-level law would attain the minimum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem roothigh18_result (ha : 1 < α) (hl : 0 < l) (hm : 0 < m)
    (hh : log ↑(l+m : ℕ) < h) :
    {u : ℝ | Orbit11Root 1 l m α h u}.Finite := by
  by_contra hi
  change rootrows18Many 1 l m α h at hi
  letI : NeZero (1+l+m) := ⟨by omega⟩
  let B := Orbit11Block.canon (le_refl (1+l+m))
  have R := (rootconst18_series ha Nat.one_pos hl hm hi).1 (1/2) (by norm_num)
  have hw := roothigh18_strict B ha hl R.shape (R.scale ha)
  obtain ⟨he,hv⟩ := rootends18_result B ha hl hm hi
  have hn : 1+l+m-1 = l+m := by omega
  have hr : h < log ↑(1+l+m : ℕ) := by simpa only [Nat.cast_add] using R.hi
  have hmin := roothigh18_minimum (n := 1+l+m) ha (by omega) (by rwa [hn]) hr
  rw [hn,← he,min_self,hv] at hmin
  exact hw.ne hmin

end Selection
