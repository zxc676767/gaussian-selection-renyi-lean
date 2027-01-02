import Run18TailZoneNear

/-! Locate the sole possible window directly from the integer formula, including the end cells. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

def tailzone18Find (n : ℕ) (m : ℝ) :=
  let r := rung18Index n m
  if m < tailtie18Mid (r-1) then r-1 else r

theorem tailzone18_find [NeZero n] {ε : ℝ} (hp : 0 < m)
    (hh : tailzone18Near n d ε m) : tailzone18Find n m = d := by
  obtain ⟨hd,hn,⟨hl,hr⟩,_⟩ := hh
  have he : d ≤ rung18Index n m := by
    have ht : d-1 < n := by omega
    have hv := (tailtie18_mid (d-1)).1.trans hl
    have hb := mt (rung18_index_le hp ht).mp hv.not_le
    omega
  have hf : rung18Index n m ≤ d+1 := by
    by_cases ht : d+1 < n
    · exact (rung18_index_le hp ht).mpr (hr.trans (tailtie18_mid d).2).le
    exact (rung18_first (NeZero.pos n) hp).1.2.trans (not_lt.mp ht)
  unfold tailzone18Find
  rcases (show rung18Index n m = d ∨ rung18Index n m = d+1 by omega) with hx|hx
  · simp only [hx,if_neg hl.asymm]
  simp only [hx,Nat.add_sub_cancel,if_pos hr]

theorem tailzone18_find_iff [NeZero n] {ε : ℝ} (hp : 0 < m) :
    tailzone18Near n (tailzone18Find n m) ε m ↔ ∃ d, tailzone18Near n d ε m := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨d,hd⟩
  rwa [tailzone18_find hp hd]

end Selection
