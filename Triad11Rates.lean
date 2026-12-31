import Triad11Flow

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {β S z : ℝ} {B M Q R U V : ℝ → ℝ}

def triad11Z3 (β S : ℝ) (B M Q R : ℝ → ℝ) (z : ℝ) :=
  triad11Factor 3 S B M z*triad11P3 β (Q z) (R z)

def triad11Z4 (β S : ℝ) (B M Q R U : ℝ → ℝ) (z : ℝ) :=
  triad11Factor 4 S B M z*triad11P4 β (Q z) (R z) (U z)

def triad11Z5 (β S : ℝ) (B M Q R U V : ℝ → ℝ) (z : ℝ) :=
  triad11Factor 5 S B M z*triad11P5 β (Q z) (R z) (U z) (V z)

theorem triad11_rates (S : ℝ) (hb : 0 < B z) (hm : 0 < M z)
    (hB : HasDerivAt B (-β) z)
    (hM : HasDerivAt M ((1-Q z)*M z/B z) z)
    (hQ : HasDerivAt Q (triad11AQ (Q z) (R z)/B z) z)
    (hR : HasDerivAt R (triad11BR (Q z) (R z) (U z)/B z) z)
    (hU : HasDerivAt U (triad11C (Q z) (U z) (V z)/B z) z) :
    HasDerivAt (triad11Z3 β S B M Q R) (triad11Z4 β S B M Q R U z) z ∧
    HasDerivAt (triad11Z4 β S B M Q R U) (triad11Z5 β S B M Q R U V z) z := by
  have h3 : HasDerivAt (triad11Factor 3 S B M)
      (triad11Factor 4 S B M z*((↑(3:ℕ):ℝ)*β-1+Q z)) z := by
    convert triad11_factor 2 S hb hm hB hM using 1
    norm_num
  have h4 : HasDerivAt (triad11Factor 4 S B M)
      (triad11Factor 5 S B M z*((↑(4:ℕ):ℝ)*β-1+Q z)) z := by
    convert triad11_factor 3 S hb hm hB hM using 1
    norm_num
  constructor
  · convert triad11_factor_mul h3 (triad11_flow3 β hQ hR) using 1
    unfold triad11Z4 triad11P4 triad11P3D triad11AQ triad11BR
    push_cast
    ring
  convert triad11_factor_mul h4 (triad11_flow4 β hQ hR hU) using 1
  unfold triad11Z5 triad11P5 triad11P3D triad11AQ triad11BR triad11C
  dsimp only
  push_cast
  ring

end Selection
