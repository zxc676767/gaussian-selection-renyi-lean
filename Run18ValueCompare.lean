import Run18ValueIntegral
import Run18ValueShape
import Run18BinarySupport

/-! A two-sided comparison valid at every admissible large mass, whenever
the other coordinates are equal and positive. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b c : ℝ}

theorem value18_upper (hp : Law p) (i : Fin n) (hb : p i ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    gaussianWidth p ≤ (1-p i)*v + bin18G (p i) + (↑(n-1 : ℕ) : ℝ)*clip10U v := by
  obtain ⟨z,hz⟩ := bin18_inverse hb
  have h := barrier18_threshold hp i v z
  rw [←hz,bin18_profile]
  rw [←hz,clip10U] at h
  have he : gaussianPhi (-z) = 1-gaussianPhi z := by linarith only [triad_phi_add_neg z]
  rw [he] at h
  linarith only [h]

theorem value18_compare (hn : 1 < n) (hp : Law p) (ht : TwoMass p 1 (n-1) b c) (v : ℝ) :
    - (1/((↑(n-1 : ℕ) : ℝ)*gaussianOmega v)) ≤
        gaussianWidth p - ((1-b)*v + bin18G b) ∧
    gaussianWidth p - ((1-b)*v + bin18G b) ≤ (↑(n-1 : ℕ) : ℝ)*clip10U v := by
  obtain ⟨hb,hr,i,hi,hs⟩ := value18_shape hn hp ht
  obtain ⟨a,ha⟩ := bin18_optimal hp hr (fun i => measurable_pi_apply i)
    (canonical_indep n) (canonical_map n)
  change gaussianWidth p = (∫ x, bin18Max a x ∂gaussianSpace n) - ∑ j, p j*a j at ha
  have hu := value18_upper hp i (hi.symm ▸ hb) v
  rw [hi] at hu
  rw [hs a] at ha
  exact ⟨by linarith only [ha,value18_basic hn i a v hb],by linarith only [hu]⟩

end Selection
