import Run18EnvelopeLimit

/-! The record level can be realized inside every sufficiently large
power window. There is no assertion of a unique peak index. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem envelope18_window {t w q : ℝ} (ht : t < dagger18Z) (hw : dagger18Z < w)
    (hq : 1 < q) :
    ∀ᶠ d : ℕ in atTop,
      (∀ j ≥ d, 2 * envelope18Peak j * log j < w) ∧
      ∃ k ≥ d, envelope18Peak k = envelope18Tail d ∧
        log k < q * log d ∧ t < 2 * envelope18Peak k * log k := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  have hc := lt_mul_of_one_lt_left hz hq
  obtain ⟨x,hx,hu⟩ := exists_between (lt_min hw hc)
  obtain ⟨hw',hq'⟩ := lt_min_iff.mp hu
  have hl := (tendsto_order.mp envelope18_limit).1 t ht
  have hr := (tendsto_order.mp (envelope18_limit.const_mul q)).1 x hq'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp envelope18_limit).2 x hx)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,hl,hr]
    with d hd h₂ hlow hhigh
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0:ℝ) < d := zero_lt_one.trans_le hd1
  have up (j : ℕ) (hj : d ≤ j) : 2 * envelope18Peak j * log j < x := by
    obtain ⟨_,_,_,he⟩ := envelope18_max (h₂.trans hj)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he j le_rfl) (by norm_num))
      (log_nonneg (hd1.trans (Nat.cast_le.mpr hj)))) (hN j (hd.trans hj))
  refine ⟨fun j hj => (up j hj).trans hw',?_⟩
  obtain ⟨k,hk,he,_⟩ := envelope18_max h₂
  have hd' := (Finset.mem_Ico.mp hk).1
  have hp := envelope18_lower h₂
  refine ⟨k,hd',he.symm,?_,?_⟩
  · have ht' := up k hd'
    rw [←he] at ht'
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*envelope18Tail d by positivity)
    exact (ht'.trans hhigh).trans_eq (by ring)
  rw [←he]
  exact hlow.trans_le (mul_le_mul_of_nonneg_left
    (log_le_log hd0 (Nat.cast_le.mpr hd')) (by positivity))

end Selection
