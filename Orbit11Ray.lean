import Orbit11Canon
import ScoreDeriv
import Attainment

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {n k l m : ℕ} {p : Fin n → ℝ} {u d x y z : ℝ}

def orbit11D (k l m : ℕ) (u d t : ℝ) :=
  gaussianPhi t ^ k * gaussianPhi (t + u*d) ^ l * gaussianPhi (t+d) ^ m

def orbit11J (k l m : ℕ) (u d w : ℝ) :=
  ∫ t, orbit11D k l m u d t * gaussianOmega (t-w)

def orbit11A (k l m : ℕ) (u d : ℝ) := orbit11J k l m u d 0
def orbit11B (k l m : ℕ) (u d : ℝ) := orbit11J k l m u d (-(u*d))
def orbit11C (k l m : ℕ) (u d : ℝ) := orbit11J k l m u d (-d)

namespace Orbit11Block
variable (B : Orbit11Block n k l m)

def offsets (u d : ℝ) := B.vector 0 (-(u*d)) (-d)

def ray (u d : ℝ) :=
  B.vector (orbit11A k l m u d) (orbit11B k l m u d) (orbit11C k l m u d)

def seed := B.vector (1/(k+l+m:ℝ)) (1/(k+l+m:ℝ)) (1/(k+l+m:ℝ))

theorem seed_ok (hk : 0 < k) : Law B.seed ∧ positiveSupport B.seed = B.support := by
  have h₀ : (0:ℝ) < k + l + m := by positivity
  have h : (0:ℝ) < 1/(k+l+m:ℝ) := by positivity
  refine ⟨(B.vector_law h h h).mpr ?_,B.supported h h h⟩
  rw [← add_mul,← add_mul]
  field_simp

theorem kernel (hp : positiveSupport p = B.support) (u d t : ℝ) :
    gaussianK p (B.offsets u d) t = orbit11D k l m u d t := by
  rw [gaussianK,hp,offsets,B.prod _ _ _ (fun c => gaussianPhi (t-c))]
  simp only [orbit11D,sub_zero,sub_neg_eq_add]

theorem score (hp : positiveSupport p = B.support) (u d : ℝ) :
    gaussianJ p (B.offsets u d) = orbit11J k l m u d := by
  ext w
  simp only [gaussianJ,orbit11J,B.kernel hp]

theorem ray_score (hp : positiveSupport p = B.support) (u d : ℝ) {i : Fin n}
    (hi : i ∈ B.support) :
    gaussianJ p (B.offsets u d) (B.offsets u d i) = B.ray u d i := by
  rw [B.score hp,offsets,ray]
  simp only [support,Finset.mem_union] at hi
  rcases hi with (h|h)|h
  · rw [B.vecA h,B.vecA h]
    rfl
  · rw [B.vecB h,B.vecB h]
    rfl
  rw [B.vecC h,B.vecC h]
  rfl

theorem ray_pick [NeZero n] (hk : 0 < k) (u d : ℝ) :
    pickMass (gaussianSpace n) (rule B.seed (fun i x => x i) (B.offsets u d)) = B.ray u d := by
  obtain ⟨hp,he⟩ := B.seed_ok hk
  obtain ⟨r,hr⟩ := active_exists hp
  ext i
  by_cases hi : i ∈ B.support
  · have hi' : 0 < B.seed i := mem_positiveSupport.mp (he.symm ▸ hi)
    exact (pickMass_gaussianJ hi' _).trans (B.ray_score he u d hi)
  have hz : gaussianSpace n
      {x | rule B.seed (fun j y => y j) (B.offsets u d) x = i} = 0 := by
    apply measure_mono_null _ (ae_iff.mp (rule_wins (canonical_scores n).2.2 hr (B.offsets u d)))
    intro x hx hw
    have h : rule B.seed (fun j y => y j) (B.offsets u d) x = i := hx
    exact hi (he ▸ mem_positiveSupport.mpr (show 0 < B.seed i from h ▸ hw.1))
  simp [pickMass,hz,ray,B.vecZero hi]

theorem ray_law [NeZero n] (hk : 0 < k) (u d : ℝ) : Law (B.ray u d) := by
  rw [← B.ray_pick hk]
  exact mass_law _ (rule_measurable (Z := fun i (x : Fin n → ℝ) => x i)
    (fun i => measurable_pi_apply i) _ _)

end Orbit11Block

end Selection
