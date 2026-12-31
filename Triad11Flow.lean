import Triad11Normalized

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def triad11Factor (k : ℕ) (S : ℝ) (B M : ℝ → ℝ) (z : ℝ) :=
  S / ((B z)^k*M z)

variable {z S β : ℝ} {B M Q R U V : ℝ → ℝ}

theorem triad11_factor (k : ℕ) (S : ℝ) (hb : 0 < B z) (hm : 0 < M z)
    (hB : HasDerivAt B (-β) z)
    (hM : HasDerivAt M ((1-Q z)*M z/B z) z) :
    HasDerivAt (triad11Factor (k+1) S B M)
      (triad11Factor (k+2) S B M z*((k+1:ℝ)*β-1+Q z)) z := by
  convert (hasDerivAt_const z S).div ((hB.pow (k+1)).mul hM)
    (mul_pos (pow_pos hb _) hm).ne' using 1
  unfold triad11Factor
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
  field_simp
  ring

theorem triad11_factor_mul {k : ℕ} {P : ℝ → ℝ} {d : ℝ} 
    (hZ : HasDerivAt (triad11Factor k S B M)
      (triad11Factor (k+1) S B M z*((k:ℝ)*β-1+Q z)) z)
    (hP : HasDerivAt P (d/B z) z) :
    HasDerivAt (fun t => triad11Factor k S B M t*P t)
      (triad11Factor (k+1) S B M z*(((k:ℝ)*β-1+Q z)*P z+d)) z := by
  convert hZ.mul hP using 1
  unfold triad11Factor
  rw [pow_succ,mul_right_comm ((B z)^k),div_mul_eq_div_div]
  ring

def triad11AQ (q r : ℝ) := (2*q-1)*q-r
def triad11BR (q r s : ℝ) := (3*q-2)*r-s
def triad11C (q s t : ℝ) := (4*q-3)*s-t
def triad11P3D (β q r s : ℝ) := (3*β-3+6*q)*triad11AQ q r-triad11BR q r s

theorem triad11_flow3 (β : ℝ) (hQ : HasDerivAt Q (triad11AQ (Q z) (R z)/B z) z)
    (hR : HasDerivAt R (triad11BR (Q z) (R z) (U z)/B z) z) :
    HasDerivAt (fun t => triad11P3 β (Q t) (R t))
      (triad11P3D β (Q z) (R z) (U z)/B z) z := by
  have h := ((hQ.const_sub 1).const_mul (3*β)).const_sub (2*β^2)
  convert (((h.add_const 1).sub (hQ.const_mul 3)).add ((hQ.pow 2).const_mul 3)).sub hR using 1
  unfold triad11P3D
  push_cast
  ring

theorem triad11_flow4 (β : ℝ) (hQ : HasDerivAt Q (triad11AQ (Q z) (R z)/B z) z)
    (hR : HasDerivAt R (triad11BR (Q z) (R z) (U z)/B z) z)
    (hU : HasDerivAt U (triad11C (Q z) (U z) (V z)/B z) z) :
    let q := Q z
    let r := R z
    let s := U z
    let t := V z
    HasDerivAt (fun v => triad11P4 β (Q v) (R v) (U v))
      ((triad11AQ q r*triad11P3 β q r+(3*β-1+q)*triad11P3D β q r s+
        6*(triad11AQ q r)^2+(3*β-3+6*q)*((4*q-1)*triad11AQ q r-triad11BR q r s)-
        (3*triad11AQ q r*r+(3*q-2)*triad11BR q r s-triad11C q s t))/B z) z := by
  intro q r s t
  have h1 := (hQ.const_add (3*β-1)).mul (triad11_flow3 β hQ hR)
  have h2 := ((hQ.const_mul 6).const_add (3*β-3)).mul
    ((((hQ.const_mul 2).sub_const 1).mul hQ).sub hR)
  have h3 := (((hQ.const_mul 3).sub_const 2).mul hR).sub hU
  convert (h1.add h2).sub h3 using 1
  unfold q r s t triad11AQ
  ring

end Selection
