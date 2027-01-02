import Run18TraceCrossValue
import Run18TailWidthBase
import Run18TailFlatPattern

/-! The binary competitor bounds the normalized width of every minimizing law in every dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinymin18_bound (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false (1+u) h p) : tailwidth18Z p u h ≤ tailcurve18Z 1 u h := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  obtain ⟨k,hk,hn,_⟩ := tailflat18_pattern (j:=j) ha hh ho
    (fun i => hj i (Finset.mem_univ i))
  have H : 1 ≤ n := hk.trans_le hn
  obtain ⟨hl,he,_,hw⟩ := tailbr18_feasible Nat.one_pos H ha hh
  have hmin : IsMinOn gaussianWidth {q | Law q ∧ entropy (1+u) q = h} p := ho.2.2
  have hc := (isMinOn_iff.mp hmin _ ⟨hl,he⟩).trans_eq hw
  rw [tailwidth18Z,tailcurve18Z,tailcurve18D,mul_sub,← mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
    (centerlaw18_radius u).le) (by positivity)) le_rfl

end Selection
