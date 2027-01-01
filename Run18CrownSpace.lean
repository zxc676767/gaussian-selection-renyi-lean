import Run18CrownNext
import Run18BulkRate

/-! At order 1 + L/k the guaranteed score separation times
the order increment is eventually larger than every D < L. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def crown18A (L k : ℝ) := 1+L/k

variable {L k D : ℝ}

theorem crown18_small (L : ℝ) : Tendsto (fun k : ℝ => L/k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

theorem crown18_order (hL : 0 < L) :
    ∀ᶠ k : ℝ in atTop, 1 < crown18A L k ∧ crown18A L k ≤ 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(crown18_small L).eventually
    (gt_mem_nhds zero_lt_one)] with k hk hu
  exact ⟨lt_add_of_pos_right _ (div_pos hL hk),
    by unfold crown18A; change L/k < 1 at hu; linarith only [hu]⟩

theorem crown18_space (hL : 0 < L) (hd : D < L) :
    ∀ᶠ k : ℝ in atTop, ∀ {n : ℕ}, 2 < n → barrier18K (n-1) = k →
      D ≤ bulk18Space n (crown18A L k-1) := by
  have he := ((crown18_small L).const_sub L).sub ((crown18_small L).sqrt.const_mul 3)
  rw [sqrt_zero,mul_zero,sub_zero,sub_zero] at he
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (lt_mem_nhds hd)] with k hk hf
  intro n hn hh
  have hm : k ≤ barrier18K n := hh.ge.trans (crown18_mono hn)
  have hb := div_pos hL hk
  have hx : L/k * rankR (L/k) = 3*√(L/k) := by
    have ht := sqrt_pos.mpr hb
    unfold rankR
    rw [← mul_div_assoc,div_eq_iff ht.ne']
    nlinarith only [sq_sqrt hb.le]
  change D < L-L/k-3*√(L/k) at hf
  rw [bulk18Space,crown18A,add_sub_cancel_left]
  linarith only [hf,hx,mul_le_mul_of_nonneg_left hm hb.le,div_mul_cancel₀ L hk.ne']

end Selection
