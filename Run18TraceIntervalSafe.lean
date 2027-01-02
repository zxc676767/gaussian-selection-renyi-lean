import Run18TailFlatResult

/-! Simultaneously separate both endpoints of a fixed interval from the finite list of limiting transitions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trint18_clear (hx : tailflat18Off n x) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j : Fin (n-1), e < |x-rung18Next (j.val+1)| := by
  apply eventually_all.mpr
  intro j
  have hn := hx (j.val+1) (Nat.succ_pos _) (by omega)
  exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hn)))

theorem trint18_safe (hx : tailflat18Off n x) (hy : tailflat18Off n y) (he : 0 < ε) :
    ∃ e ∈ Ioo (0:ℝ) ε, ∀ j : Fin (n-1),
      e < |x-rung18Next (j.val+1)| ∧ e < |y-rung18Next (j.val+1)| := by
  have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 ε := Ioo_mem_nhdsGT he
  obtain ⟨e,ht,ha,hb⟩ := (hh.and ((trint18_clear hx).and (trint18_clear hy))).exists
  exact ⟨e,ht,fun j => ⟨ha j,hb j⟩⟩

end Selection
