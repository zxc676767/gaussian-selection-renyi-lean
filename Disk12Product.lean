import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Selection
open Metric Complex

/-- Reflection of the affine factor z + a through the boundary of the disk. -/
def disk12Flip (r : ℝ) (a z : ℂ) : ℂ := (r : ℂ)^2 + z * (starRingEnd ℂ) a

theorem disk12_on_circle {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) (a : ℂ) :
    ‖disk12Flip r a z‖ = r * ‖z + a‖ := by
  have he : disk12Flip r a z = z * (starRingEnd ℂ) (z + a) := by
    rw [disk12Flip, map_add, mul_add, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hz, Complex.ofReal_pow]
  rw [he, norm_mul, hz]
  change r * ‖star (z + a)‖ = _
  rw [norm_star]

theorem disk12_flip_zero {r : ℝ} (a : ℂ) :
    ‖disk12Flip r a 0‖ = r^2 := by
  simp [disk12Flip, norm_pow]

def disk12V (x y z : ℂ) := (x+z)*(y+z)*((x+z)+(y+z))

/-- Three tying lines can be handled on one complex line, including simultaneous ties. -/
theorem disk12_vandermonde {x y : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 r)) (n : ℕ)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖disk12V x y z ^ n * f z‖ ≤ M) :
    (2*r^3)^n * ‖f 0‖ ≤ M := by
  let P : ℂ → ℂ := fun z => 2 * disk12Flip r x z * disk12Flip r y z * disk12Flip r ((x+y)/2) z
  have hd : Differentiable ℂ (fun z => P z ^ n) := by
    unfold P disk12Flip
    fun_prop
  have ht : DiffContOnCl ℂ (fun z => P z ^ n * f z) (ball 0 r) :=
    ⟨hd.differentiableOn.mul hf.1,hd.continuous.continuousOn.mul hf.2⟩
  have ep : ‖P 0‖ = 2 * (r^2)^3 := by
    unfold P
    simp only [norm_mul, disk12_flip_zero, norm_ofNat]
    ring
  have hz : ∀ z ∈ frontier (ball (0:ℂ) r), ‖P z ^ n * f z‖ ≤ (r^3)^n * M := by
    rw [frontier_ball (0:ℂ) hr.ne']
    intro z zmem
    have he : ‖z‖ = r := by simpa [Metric.mem_sphere] using zmem
    have hv : disk12V x y z = 2 * (z+x) * (z+y) * (z + (x+y)/2) := by
      unfold disk12V
      ring
    have hp : ‖P z‖ = r^3 * ‖disk12V x y z‖ := by
      unfold P
      rw [hv]
      simp only [norm_mul, disk12_on_circle he]
      ring
    rw [norm_mul, norm_pow, hp, mul_pow, mul_assoc, ← norm_pow, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (hb z he) (by positivity)
  have hc := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ht hz
    (subset_closure (mem_ball_self hr))
  change ‖P 0 ^ n * f 0‖ ≤ _ at hc
  rw [norm_mul, norm_pow, ep, show 2*(r^2)^3 = r^3*(2*r^3) by ring, mul_pow, mul_assoc] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

end Selection
