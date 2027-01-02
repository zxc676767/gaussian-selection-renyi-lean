import Run18TracePower
import Run18QuotaValue

/-! The independent binary formula under any of the trace constraints
in the selection theorem. Both equality and budget constraints are sharp. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {ψ : ℝ → ℝ} {u : ℝ}

theorem trace18_width (hn : 1 < n) (hs : Trace18 ψ) (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    IsGreatest (gaussianWidth '' {p : Fin n → ℝ | Law p ∧ trace18S ψ p = trace18B ψ u})
      (√2 * bin18G u) ∧
    IsGreatest (gaussianWidth '' {p : Fin n → ℝ | Law p ∧ trace18S ψ p ≤ trace18B ψ u})
      (√2 * bin18G u) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,by linarith only [hu.2]⟩
  have hp := quota18_vec_law i j (Ioo_subset_Icc_self ht)
  have he : trace18S ψ (quota18Vec i j u) = trace18B ψ u := quota18_pair_sum hij u hs.zero
  have hw : gaussianWidth (quota18Vec i j u) = √2*bin18G u := (mix18_binary hij.symm ht).1
  have hb (p : Fin n → ℝ) (hp : Law p) (h : trace18S ψ p ≤ trace18B ψ u) :
      gaussianWidth p ≤ √2 * bin18G u :=
    quota18_value hn hp hu (fun _ ha _ => trace18_power hs hp ha hu h)
  constructor
  · refine ⟨⟨_,⟨hp,he⟩,hw⟩,?_⟩
    rintro _ ⟨q,⟨hq,h⟩,rfl⟩
    exact hb q hq h.le
  · refine ⟨⟨_,⟨hp,he.le⟩,hw⟩,?_⟩
    rintro _ ⟨q,⟨hq,h⟩,rfl⟩
    exact hb q hq h

end Selection
