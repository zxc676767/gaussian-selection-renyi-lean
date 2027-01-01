import Pack17Digit
import Dot17Table

namespace Selection

/-- 384 bits per coefficient, with enough space even for the full sum. -/
def pack17Base : ℕ := 2^384
def pack17Left (w u : Dot17Vector) :=
  pack17Low pack17Base (fun i => w (i/64) (i%64)*u (i/64) (i%64)) 1792
def pack17Right (v : Dot17Vector) :=
  pack17High pack17Base (fun i => v (i/64) (i%64)) 1792

def Pack17Check (p L R : ℕ) : Prop :=
  let d := pack17Digit pack17Base 1792 L R
  d ≤ p*10^80 + 10^80 ∧ p*10^80 ≤ d+10^80

variable {w u v : Dot17Vector} {a b : ℝ} {p : ℕ}

theorem pack17_bound {z t : ℕ} (hz : dot17Factor z ≤ (t:ℝ)) : z ≤ t*10^36 := by
  rw [dot17Factor,div_le_iff₀ (by norm_num)] at hz
  exact_mod_cast hz

theorem pack17_product (hw : Dot17Weights w) (hu : Dot17Phi u a) (hv : Dot17Phi v b) :
    pack17Digit pack17Base 1792 (pack17Left w u) (pack17Right v) = dot17Nat w u v := by
  have h₁ (i : ℕ) (hi : i < 1792) : w (i/64) (i%64)*u (i/64) (i%64) ≤
      (20*10^36)*(1*10^36) := by
    have hk : i/64 < 28 := by omega
    have hj := Nat.mod_lt i (by decide : 0 < 64)
    exact Nat.mul_le_mul (pack17_bound (t := 20) (by norm_num; exact (hw _ hk _ hj).1))
      (pack17_bound (t := 1) (by norm_num; exact (hu _ hk _ hj).1))
  have h₂ (i : ℕ) (hi : i < 1792) : v (i/64) (i%64) ≤ 1*10^36 := by
    apply pack17_bound
    norm_num
    exact (hv _ (by omega) _ (by omega)).1
  have hd := pack17_digit (q := pack17Base) (by decide +kernel) (by decide +kernel) h₁ h₂
  exact hd.trans (pack17_flatten (fun k i => w k i*u k i) v 28)

theorem pack17_sample (hw : Dot17Weights w) (hu : Dot17Phi u a) (hv : Dot17Phi v b)
    (hc : Pack17Check p (pack17Left w u) (pack17Right v)) : Bound17Sample p a b := by
  unfold Pack17Check at hc
  rw [pack17_product hw hu hv] at hc
  exact dot17_sample hw hu hv hc

end Selection
