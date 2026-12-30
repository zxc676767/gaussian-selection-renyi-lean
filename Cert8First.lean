import Cert8Anchor
import Cert8Enclose

/-! A single exact integer comparison calibrates the origin of the
piecewise differential proof. -/
noncomputable section
namespace Selection

theorem cert8_even_36 (n : ℕ) :
    gridSum 0 n (-36) * (gridFact 0 n:ℝ) = cert8Numer 0 36 n := by
  simpa using cert8_numer 0 36 n

theorem cert8_bottom_pos (n : ℕ) : 0 < (cert8Bottom n:ℝ) := by
  rw [cert8Bottom,Nat.cast_mul,← cert8_even_36]
  exact mul_pos (mul_pos (gridSum_pos ..) (Nat.cast_pos.mpr (gridFact_pos ..)))
    (Nat.cast_pos.mpr (gridFact_pos ..))

theorem cert8_inv_fraction (n : ℕ) :
    cert8Inv n (-23) = ((cert8Top n:ℝ)-cert8Sub n)/cert8Bottom n := by
  have h1 : gridSum 1 n (-36) * (gridFact 1 n:ℝ) = cert8Numer 1 36 n :=
    by simpa using cert8_numer 1 36 n
  have h2 : gridSum 0 n (-23) * (gridFact 0 n:ℝ) = cert8Numer 0 23 n :=
    by simpa using cert8_numer 0 23 n
  have h3 : gridSum 1 n (-23) * (gridFact 1 n:ℝ) = cert8Numer 1 23 n :=
    by simpa using cert8_numer 1 23 n
  rw [eq_div_iff (cert8_bottom_pos n).ne',cert8Inv,cert8Seed,
    gridPoly,gridPoly,cert8Bottom,cert8Top,cert8Sub]
  push_cast
  rw [← h1,← h2,← h3,← cert8_even_36]
  have hp := (gridSum_pos 0 n (-36)).ne'
  field_simp
  ring

theorem cert8_seed_bounds (n : ℕ)
    (h1 : cert8Sub n < cert8Top n)
    (h2 : cert8Start*(cert8Top n-cert8Sub n) ≤ cert8Scale*cert8Bottom n)
    (h3 : cert8Scale*cert8Bottom n ≤ (cert8Start+1)*(cert8Top n-cert8Sub n)) :
    |(cert8Inv n (-23))⁻¹ - (cert8Start:ℝ)/cert8Scale| ≤ 1/10^125 := by
  have hd : (0:ℝ) < cert8Scale := by norm_num [cert8Scale]
  have hp : (0:ℝ) < (cert8Top n:ℝ)-cert8Sub n := sub_pos.mpr (Nat.cast_lt.mpr h1)
  have h4 : (cert8Start:ℝ)*((cert8Top n:ℝ)-cert8Sub n) ≤ cert8Scale*(cert8Bottom n:ℝ) := by
    rw [← Nat.cast_sub h1.le];exact_mod_cast h2
  have h5 : (cert8Scale:ℝ)*cert8Bottom n ≤ (cert8Start+1:ℝ)*((cert8Top n:ℝ)-cert8Sub n) := by
    rw [← Nat.cast_sub h1.le];exact_mod_cast h3
  rw [cert8_inv_fraction,inv_div,abs_le]
  have hl : (cert8Start:ℝ)/cert8Scale ≤ (cert8Bottom n:ℝ)/((cert8Top n:ℝ)-cert8Sub n) := (div_le_div_iff₀ hd hp).mpr (by rw [mul_comm (cert8Bottom n:ℝ)];exact h4)
  have hu : (cert8Bottom n:ℝ)/((cert8Top n:ℝ)-cert8Sub n) ≤ (cert8Start+1:ℝ)/cert8Scale := (div_le_div_iff₀ hp hd).mpr (by rw [mul_comm _ (cert8Scale:ℝ)];exact h5)
  rw [add_div] at hu
  have he : (1:ℝ)/cert8Scale = 1/10^125 := by norm_num [cert8Scale]
  constructor <;> linarith only [hl,hu,he]

theorem cert8_first_error :
    |gaussianOmega (-23) - (cert8Start:ℝ)/cert8Scale| ≤ 1/10^108 := by
  obtain ⟨h1,h2,h3⟩ := cert8_start_test
  apply (abs_sub_le _ (cert8Omega (-23)) _).trans
  exact (add_le_add (cert8_omega (by norm_num)) (cert8_seed_bounds 2400 h1 h2 h3)).trans
    (by norm_num)

end Selection
