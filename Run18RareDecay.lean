import Run18RareEstimate
import Run18RareRate

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

theorem rare18_ratio_limit : Tendsto rare18R (𝓝[>] 0) (𝓝 1) := by
  have ha := floor18_a_pos (add_pos rare18_d.1 (floor18_z_pos.trans dagger18_point.bounds.1))
  have hl := floor18_a_limit (rare18_u_limit.const_add rare18D)
  have ht := rare18_u_limit.sqrt.add (rare18_error_limit.const_add rare18D).sqrt
  have hu := ht.add ((rare18_zero.const_mul 2).div_const (√rare18D))
  have h := (hu.div hl ha.ne').const_mul rare18A
  have he : rare18A*(√dagger18Z+√rare18D)/floor18A (rare18D+dagger18Z) = 1 := by
    rw [show √rare18D = rare18A from sqrt_sq rare18_a.1.le,rare18_contact.2]
    exact div_self (mul_pos rare18_a.1
      (add_pos (zero_lt_one.trans rare18_s.1) rare18_a.1)).ne'
  rw [add_zero,mul_zero,zero_div,add_zero,←mul_div_assoc,he] at h
  exact h

theorem rare18_decay : Tendsto rare18E (𝓝[>] 0) (𝓝 0) := by
  have ht := (rare18_ratio_limit.sub_const 1).abs
  have hv := rare18_ratio_limit.mul ((rare18_error_limit.div_const 2).add rare18_zero)
  have h := (ht.add hv).add (floor18_small rare18_zero (8*rare18A))
  simp only [sub_self,abs_zero,zero_div,add_zero,mul_zero] at h
  exact h

theorem rare18_beyond {x : ℝ} (hx : x < rare18S) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p : Fin (rare18N b) → ℝ,
    Orbit11Opt false (1+b) (rare18H b) p → x < √(floor18S p b) := by
  obtain ⟨e,he,hu⟩ := rare18_gap hx
  filter_upwards [rare18_ready,(tendsto_order.mp rare18_decay).2 _ he] with b h h'
  intro p hp
  obtain ⟨_,_,ht⟩ := rare18_estimate h.1 h.2.1 h.2.2 hp
  by_contra! hh
  exact h'.not_le ((hu _ ⟨sqrt_nonneg _,hh⟩).trans ht)

end Selection
