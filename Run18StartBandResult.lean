import Run18StartBandRate

/-! An explicit initial entropy interval gives binary minimizers and full-support maximizers for every order above one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ}

theorem startband18_test (ha : 1 < α) (hh : h ∈ Ioo 0 (startband18H n α)) :
    BandTest18Large n α h := by
  have hb := sub_pos.mpr ha
  have he : exp h < 1+exp (-(startband18T n α)) :=
    (exp_lt_exp.mpr hh.2).trans_eq (exp_log (by positivity))
  have hh' := sub_pos.mpr (one_lt_exp_iff.mpr hh.1)
  have ht : startband18T n α < bandtest18K h := by
    rw [bandtest18K,one_div,log_inv]
    have hg : log (exp h-1) < -startband18T n α := (log_lt_iff_lt_exp hh').mpr (by linarith)
    linarith
  unfold startband18T at ht
  have hk := (le_max_left _ _).trans_lt ht
  have hd : 0 < startband18D n := by unfold startband18D; positivity
  have hD : startband18D n < exp ((α-1)*bandtest18K h/2) := by
    rw [← log_lt_iff_lt_exp hd]
    have hv := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt ht)
    linarith
  have hs : 1 ≤ √(bandtest18K h) := by
    simpa using Real.sqrt_le_sqrt hk.le
  unfold BandTest18Large
  refine lt_of_le_of_lt ?_ (hD.trans_le (startband18_rate (mul_pos hb (zero_lt_one.trans hk))))
  exact add_le_add le_rfl (div_le_self (by positivity) hs)

theorem startband18_result [NeZero n] (hn : 3 ≤ n) (ha : 1 < α)
    (hh : h ∈ Ioo 0 (startband18H n α)) :
    Peak18Exact n α h ∧ LowEnds18Minimum n α h :=
  (theorem27 hn ha ⟨hh.1,hh.2.trans (startband18_unit n α).2⟩).1 (startband18_test ha hh)

end Selection
