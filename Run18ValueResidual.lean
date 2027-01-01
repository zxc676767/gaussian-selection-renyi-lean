import Run18ValueStep
import Run18ValueEffective

noncomputable section
open Real Set
namespace Selection

def value18Shift (m : ℕ) :=
  (barrier18K m-value18L (barrier18K m))^2/2 + 2/(m:ℝ)

def value18Bound (a h : ℝ) (m : ℕ) :=
  √(2*π) + barrier18K m * (value18D a h m *
    (barrier18K m + value18B (value18R a h))) + value18Shift m

def value18First (a h : ℝ) (m : ℕ) :=
  (1-value18R a h)*barrier18K (m+1) + bin18G (value18R a h)

def value18Delta (a h : ℝ) (m : ℕ) :=
  orbit11Answer true (m+1) a h - value18First a h m

variable {m : ℕ} {r : ℝ}

theorem value18_shift (hm : 1 < m) (hr : r ∈ Ioo (0:ℝ) 1) :
    |barrier18K m * (value18Main (barrier18K m) r -
        ((1-r)*barrier18K (m+1) + bin18G r)) + (1-r)*log (barrier18K m)| ≤
      value18Shift m := by
  let k := barrier18K m
  let v := (k-value18L k)^2/2 + k*(barrier18K (m+1)-k)
  have hk := barrier18_K_pos hm
  have hv : 0 ≤ v :=
    add_nonneg (by positivity) (mul_nonneg hk.le (value18_step hm).1)
  have he : k * (value18Main k r - ((1-r)*barrier18K (m+1) + bin18G r)) +
      (1-r)*log k = -((1-r)*v) := by
    have hl := value18_displacement hk
    dsimp only [value18Main,v,k]
    linarith only [congrArg (fun x => (1-r)*x) hl]
  rw [he,abs_neg,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) hv)]
  exact (mul_le_of_le_one_left hv (sub_le_self _ hr.1.le)).trans
    (add_le_add_left (value18_step hm).2 _)

theorem value18_residual {a h : ℝ} (hm : 1 < m) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log (↑(m+1 : ℕ) : ℝ))) (hd : 0.92 ≤ (a-1)^2 * log (↑(m+1 : ℕ) : ℝ))
    (hk : 1 ≤ barrier18K m) :
    |barrier18K m * value18Delta a h m + (1-value18R a h)*log (barrier18K m)| ≤
      value18Bound a h m := by
  have he := value18_effective (n := m+1) (by omega) ha hh hd hk
  rw [Nat.add_sub_cancel] at he
  have hp := barrier18_K_pos hm
  have hu := mul_le_mul_of_nonneg_left he hp.le
  have habs (w : ℝ) : barrier18K m * |w| = |barrier18K m*w| := by
    rw [abs_mul,abs_of_pos hp]
  rw [habs,value18E,mul_add,mul_div_cancel₀ _ hp.ne'] at hu
  refine le_trans ?_ (add_le_add hu (value18_shift hm (value18_level ha hh.1).1))
  refine le_trans ?_ (abs_add_le _ _)
  dsimp only [value18Delta,value18First]
  exact le_of_eq (congrArg abs (by ring))

end Selection
