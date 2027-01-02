import Run18TailFlatDelete
import Run18TailFlatPattern

/-! A single detected follower suffices for a uniform bound on the entire support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinymin18_count (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false a h p) (hj : ∀ k, p k ≤ p j)
    (hs : 1-p j ≤ s * centerlaw18R u) (he : 0 < ε)
    (ht : ∃ k, ε < tailwidth18Y p j u k) (hl : s/ε < (l:ℝ)) :
    (positiveSupport p).card ≤ l := by
  obtain ⟨r,hr,_,hpat⟩ := tailflat18_pattern ha hh ho hj
  obtain ⟨S,hS,hf⟩ := tailflat18_delete ho.1 hr hpat hj u
  obtain ⟨k,hk⟩ := ht
  rw [hf,fill18Pad,hS] at hk
  split_ifs at hk with hmem
  · have hv := (lt_div_iff₀ (Nat.cast_pos.mpr hr)).mp hk
    have hv' := hv.trans_le ((div_le_iff₀ (centerlaw18_radius u)).mpr hs)
    have hx : (r:ℝ) < l := ((lt_div_iff₀ he).mpr ((mul_comm _ _).trans_lt hv')).trans hl
    have hy : r < l := Nat.cast_lt.mp hx
    obtain ⟨_,_,hm⟩ := hpat
    rw [hm.support_card]
    omega
  · exact False.elim (not_lt_of_ge he.le hk)

end Selection
