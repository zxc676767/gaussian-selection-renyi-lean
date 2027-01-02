import Run18PhaseRankCut

/-! If exactly j interior zeros are larger than x, the integral at threshold j+1 recovers x. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

variable {j : ℕ} {y : ℝ}

def phaserank18Index (F : ℝ → ℝ) (x : ℝ) := (rootdepth18Set F x 1).ncard

theorem phaserank18_at (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) (hx : x ∈ rootdepth18Set F 0 1) :
    phaserank18At F (phaserank18Index F x + 1) = x := by
  apply orbit11_cut_except hx.1
  · intro y hy hyx
    rw [phaserank18_cut hf hr hs hy]
    exact Nat.succ_le_of_lt (phaserank18_lt hs hx hy.1.le hyx)
  intro y hy hh
  rw [phaserank18_cut hf hr hs hy] at hh
  by_contra! h
  have hle := Set.ncard_le_ncard (phaserank18_mono F h.le)
    (hs.subset (phaserank18_mono F hx.1.1.le))
  exact (Nat.not_succ_le_self _) (hh.trans hle)

theorem phaserank18_image (hf : AnalyticOnNhd ℝ F (Ioc 0 1)) (hr : F 1 = 0)
    (hs : (rootdepth18Set F 0 1).Finite) :
    hs.toFinset.image (phaserank18Index F) = Finset.range (rootdepth18Set F 0 1).ncard := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have ht := hs.mem_toFinset.mp hx
    exact Finset.mem_range.mpr (phaserank18_lt hs ht le_rfl ht.1.1)
  rw [Finset.card_range,Set.ncard_eq_toFinset_card _ hs]
  apply le_of_eq
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h := congrArg (fun j => phaserank18At F (j+1)) he
  simpa only [phaserank18_at hf hr hs (hs.mem_toFinset.mp hx),
    phaserank18_at hf hr hs (hs.mem_toFinset.mp hy)] using h

end Selection
