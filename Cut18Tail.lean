import Cut18Log
import Cut18Step

/-! Uniform comparison to every finite section. -/
noncomputable section
open Real Set
namespace Selection

variable {d n k : ℕ} [NeZero n] {w : ℝ}

theorem cut18_uniform_error [NeZero d] (hd : 6 ≤ d) (hk : 0 < k)
    (hkd : k ≤ d) (hdn : d ≤ n) (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Cut n k w - orbit12Cut d k w ∈ Ico 0 (9/cut18Log d) := by
  have hp := (cut18_log_range (x := d) (by exact_mod_cast hd)).1
  have he := cut18_approx hk hkd hdn hw (lt_add_of_pos_right 1 (by positivity : 0 < 9/cut18Log d)) (cut18_log_dim hd)
  simpa only [add_comm (1:ℝ),add_sub_cancel_right,mem_Ico] using he

theorem cut18_uniform_tail (hd : 6 ≤ d) (hdk : d ≤ k)
    (hkn : k ≤ n) (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    orbit12Cut n k w - 1 < 9/cut18Log d := by
  have hp := (cut18_log_range (x := d) (by exact_mod_cast hd)).1
  have ht := cut18_tail (by omega : 0 < k) hkn hw
    (lt_add_of_pos_right 1 (by positivity : 0 < 9/cut18Log d)) ((cut18_log_dim hd).trans hdk)
  linarith only [ht]

theorem cut18_peak_error [NeZero d] (hd : 6 ≤ d) :
    ∃ j, 2 ≤ j ∧ j < d ∧ ∃ z ∈ Icc 0 (orbit11UniformWidth j),
      ∀ (m : ℕ) [NeZero m] (i : ℕ), 2 ≤ i → i < m →
      ∀ w ∈ Icc 0 (orbit11UniformWidth i),
        orbit12Cut m i w - orbit12Cut (j+1) j z < 9/cut18Log d := by
  obtain ⟨k,hk,hkd,z,hz,hm⟩ := cut18_peak (by omega : 3 ≤ d)
  obtain ⟨j,hj,hjd,hw,he⟩ := cut18_step hk hz d hkd
  have hb := (orbit12_cut_bounds (by omega : 0 < k) hkd.le hz.2).1
  have hp := (cut18_log_range (x := d) (by exact_mod_cast hd)).1
  have heps : 0 < 9/cut18Log d := by positivity
  refine ⟨j,hk.trans hj,hjd,z,⟨hz.1,hw⟩,?_⟩
  intro m inst i hi him w hw'
  rw [←he]
  have hipp : 0 < i := by omega
  rcases lt_or_ge i d with hid|hid
  · specialize hm i hi hid w hw'
    rcases le_total d m with h|h
    · linarith only [hm,(cut18_uniform_error hd hipp hid.le h hw').2]
    have hle : orbit12Cut m i w ≤ orbit12Cut d i w := by
      rw [orbit12_update hipp him.le h hw']
      exact le_max_left _ _
    linarith only [hm,hle,heps]
  linarith only [hb,cut18_uniform_tail hd hid him.le hw']

end Selection
