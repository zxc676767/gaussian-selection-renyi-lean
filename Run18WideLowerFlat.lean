import Run18RareRow
import Run18ThinTailFlat
import Run18WideIndexBase

/-! The rare-tail lower bound on a minimizing law after removing all zero coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widelower18_flat (hn : 0 < n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false a h p) (hf : ∀ i, 0 < p i) (hj : ∀ i, p i ≤ p j) :
    (1-p j)*(barrier18K n+rare18L (1-p j)-8) ≤ gaussianWidth p := by
  have ht := (tailflat18_head ho.1 ha ho.2.1 hh.2 hj).1
  obtain ⟨hl,hq⟩ := thintail18_flat ha hh ho hj
  let c := (1-p j)/((star18Set p j).card : ℝ)
  have hc : 0 < c := by
    have hne : (star18Set p j).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hl)
    obtain ⟨i,hi⟩ := hne
    exact (hf i).trans_eq (hq i hi)
  have hs : Floor18Atom p j c :=
    ⟨ho.1,hf,hc,fun i hi => hq i (Finset.mem_erase.mpr ⟨hi,mem_positiveSupport.mpr (hf i)⟩)⟩
  exact hs.rare18_row (by omega) ht.le

end Selection
