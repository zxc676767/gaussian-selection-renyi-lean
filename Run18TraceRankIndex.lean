import Run18TraceRankCount

/-! The counts at a transition and between transitions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trrank18_tie {N : ℕ} {H : Fin N → ℝ} (hs : StrictMono H) (i : Fin N) :
    trrank18Rows H (H i) = (i.val+1,i.val+1+1) := by
  have hm : (Finset.univ.filter (fun j => H j < H i)).card = i.val :=
    trrank18_count i.isLt.le fun _ => hs.lt_iff_lt
  have hp : (Finset.univ.filter (fun j => H j ≤ H i)).card = i.val+1 :=
    trrank18_count i.isLt fun _ => hs.le_iff_le.trans (Nat.lt_succ_iff.symm)
  rw [trrank18Rows,hm,hp,Nat.add_comm 1 i.val,Nat.add_comm 1 (i.val+1)]

theorem trrank18_between {H : Fin (n-1) → ℝ} (hl : 0 < l) (hn : l ≤ n)
    (hs : ∀ j : Fin (n-1), (j.val+1 < l → H j < h) ∧ (l ≤ j.val+1 → h < H j)) :
    trrank18Rows H h = (l,l) := by
  have ht : l-1 ≤ n-1 := by omega
  have he : (Finset.univ.filter (fun j => H j < h)).card = l-1 := by
    apply trrank18_count ht
    intro j
    constructor
    · exact fun hj => Classical.byContradiction fun hz => hj.not_le ((hs j).2 (by omega)).le
    exact fun hj => (hs j).1 (by omega)
  have hf : (Finset.univ.filter (fun j => H j ≤ h)).card = l-1 := by
    apply trrank18_count ht
    intro j
    constructor
    · exact fun hj => Classical.byContradiction fun hz => (not_lt_of_ge hj) ((hs j).2 (by omega))
    exact fun hj => ((hs j).1 (by omega)).le
  rw [trrank18Rows,he,hf,show 1+(l-1)=l by omega]

end Selection
