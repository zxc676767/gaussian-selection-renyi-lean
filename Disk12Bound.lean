import Disk12Numerator

noncomputable section
namespace Selection
open Metric

variable {x y : ℂ} {a : Disk12Data}

def disk12Diag (x y s D : ℂ) (a : Disk12Data) : ℂ :=
  y^2*(s+D*x-a.d 0)*a.g 1*a.g 2 +
  (-(x+y))^2*(s+D*(-x)-a.d 1)*a.g 0*a.g 2 +
  x^2*(s+D*(-(2*y+x))-a.d 2)*a.g 0*a.g 1

/-- Clearing the three denominators. The identity still holds at a tie
when the three undivided equations are satisfied. -/
theorem disk12_clear {s D Z : ℂ}
    (hs : x*s = a.u 0-a.u 1) (hD : disk12W x y * D = disk12C x y a)
    (hZ : disk12W x y ^ 2 * Z = disk12Diag x y s D a) :
    disk12W x y ^ 3 * Z = disk12N x y a := by
  have hb : disk12B x y a = disk12W x y*s := by
    rw [disk12B,← hs,disk12W]
    ring
  rw [show disk12W x y ^ 3 * Z = disk12W x y * (disk12W x y ^ 2 * Z) by ring,hZ]
  unfold disk12Diag disk12N disk12T
  rw [hb,← hD]
  ring

/-- Auxiliary bounds for the three powered entries in the numerator. -/
theorem disk12_deriv {p g d : ℂ} {β : ℝ} (hb : 0 ≤ β) (hu : β ≤ 1/4)
    (hp : ‖p‖ ≤ 1.3) (hg : ‖g‖ ≤ 7^2*(1.5+12))
    (hd : d = (β:ℂ)*p*g) : ‖d‖ ≤ 215 := by
  rw [hd,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  apply le_trans (b := (1/4*1.3*(7^2*(1.5+12)) : ℝ))
  · gcongr
  · norm_num

/-- The radius is that of the simultaneous translation of the two price gaps.
The holomorphic continuation and input bounds occur explicitly in the hypotheses. -/
theorem disk12_bound {D Z : ℂ → ℂ}
    (hd : DiffContOnCl ℂ D (ball 0 (1/4))) (hz : DiffContOnCl ℂ Z (ball 0 (1/4)))
    (ha : ∀ z : ℂ, ‖z‖ = 1/4 → ‖x+z‖ ≤ 6 ∧ ‖y+z‖ ≤ 6 ∧
       ∃ a : Disk12Data, a.bounded ∧
         disk12W (x+z) (y+z) * D z = disk12C (x+z) (y+z) a ∧
         disk12W (x+z) (y+z)^3 * Z z = disk12N (x+z) (y+z) a) :
    ‖D 0‖ ≤ 998.4 ∧ ‖Z 0‖ ≤ 884736000000000 := by
  have hd' := disk12_vandermonde (x := x) (y := y) (M := 31.2) (by norm_num) hd 1
    (fun z h => by
      obtain ⟨hx,hy,b,hb,hc,_⟩ := ha z h
      change ‖disk12W (x+z) (y+z) ^ 1 * D z‖ ≤ _
      rw [pow_one,hc]
      exact disk12_c_bound hx hy hb)
  have hz' := disk12_vandermonde (x := x) (y := y) (M := 27000000000)
    (by norm_num) hz 3 (fun z h => by
      obtain ⟨hx,hy,b,hb,_,hn⟩ := ha z h
      change ‖disk12W (x+z) (y+z) ^ 3 * Z z‖ ≤ _
      rw [hn]
      exact disk12_n_bound hx hy hb)
  constructor
  · linarith only [hd']
  · linarith only [hz']

theorem disk12_domain {u v b t : ℝ} (hu : |u| ≤ 4.32) (hv : |v| ≤ 4.32)
    (hb : b ≤ 0.87) (ht : t ≤ 1/4) :
    |u|+b+t < 6 ∧ |v|+b+t < 6 ∧ b+1.42*t < 1.3 ∧ (2:ℝ) < 1.42^2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · norm_num

end Selection
