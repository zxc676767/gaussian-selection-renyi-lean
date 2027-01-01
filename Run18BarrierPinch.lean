import Run18BarrierRace
import Run18BarrierHalf
import Run18BarrierRefine
import Run18BarrierChoice

/-! The constant-scale obstruction before eliminating the order in
the exponentially small factor. -/
noncomputable section
open Real
namespace Selection

def barrier18T (a : ℝ) := 1/(a-1) + 1 + log 2/2

def barrier18L (k : ℝ) := bin18Lambda -
  barrier18C/log 2 * ((1/k)/(1+2*log k) + 1/(1+k^2))

theorem barrier18_T_pos {a : ℝ} (ha : 1 < a) : 0 < barrier18T a := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hp := sub_pos.mpr ha
  unfold barrier18T
  positivity

theorem barrier18_price {k : ℝ} (hk : 1 ≤ k) :
    barrier18L k * log 2 ≤ bin18Lambda * log 2 - barrier18Error k (barrier18Z k) := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have he := barrier18_overshoot (barrier18_z_pos k)
  rw [barrier18_pdf,barrier18_z_pdf hk,barrier18_z_sq hk] at he
  rw [barrier18L,sub_mul,mul_right_comm (barrier18C/log 2),div_mul_cancel₀ _ hh.ne',
    mul_add,←mul_div_assoc,←mul_div_assoc barrier18C 1 (1+k^2),mul_one,barrier18Error]
  linarith only [he]

theorem barrier18_pinch {n : ℕ} [NeZero n] {a : ℝ} (hn : 2 < n) (ha : 1 < a)
    (hr : Barrier18Race n a) (hk : 1 ≤ barrier18K (n-1)) :
    barrier18T a * barrier18L (barrier18K (n-1)) *
      (1-exp (-((a-1)*log (↑(n-1 : ℕ) : ℝ)))) <
        barrier18K (n-1)+barrier18Z (barrier18K (n-1)) := by
  let k := barrier18K (n-1)
  let F := 1-exp (-((a-1)*log (↑(n-1 : ℕ) : ℝ)))
  have ht := barrier18_T_pos ha
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  have hg := log_pos (show (1:ℝ) < ↑(n-1 : ℕ) by exact_mod_cast (show 1 < n-1 by omega))
  have hf : 0 < F := sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (sub_pos.mpr ha) hg)))
  have hz : 0 < k + barrier18Z k :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one hk) (barrier18_z_pos k)
  obtain ⟨b,hb,hd⟩ := barrier18_witness hn ha hr (barrier18Z k)
  have hu : barrier18L k * log 2 ≤ (1-b)*(k+barrier18Z k) :=
    (barrier18_price hk).trans hd
  have hm : barrier18T a * ((1-b)*F) < log 2 :=
    (mul_le_mul_of_nonneg_left (barrier18_refined (by omega) ha hb) ht.le).trans_lt
      (barrier18_half_mass ha)
  change barrier18T a * barrier18L k * F < k + barrier18Z k
  apply lt_of_mul_lt_mul_right _ hh.le
  linarith only [mul_le_mul_of_nonneg_left hu (mul_pos ht hf).le,
    mul_lt_mul_of_pos_right hm hz]

end Selection
