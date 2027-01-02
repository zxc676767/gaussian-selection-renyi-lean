import Run18ScaleGlueResult
import Run18ScaleChainResult

/-! An analytic profile with a finite limit and two decaying derivatives extends through the endpoint with both derivatives zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

def scalecompact18E (p : ℝ → ℝ) (L : ℝ) :=
  scaleglue18F (fun t => p (orbit11Lift t)) L

theorem scalecompact18_first (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L)) :
    ContDiff ℝ 1 (scalecompact18E p L) ∧
      deriv (scalecompact18E p L) = scalecompact18E (scalelimit18D p) 0 := by
  exact scaleglue18_result (q := fun t => scalelimit18D p (orbit11Lift t))
    (hl.comp scalelimit18_top) (fun _ ht => scalechain18_first hp ht)
    (scalelimit18_result hp.tail).1 (fun _ ht => (scalechain18_second hp ht).continuousAt)

theorem scalecompact18_second (hp : ScaleSmooth18 p) :
    ContDiff ℝ 1 (scalecompact18E (scalelimit18D p) 0) ∧
      deriv (scalecompact18E (scalelimit18D p) 0) = scalecompact18E (scalelimit18DD p) 0 := by
  have he := scalelimit18_result hp.tail
  exact scaleglue18_result he.1 (fun _ ht => scalechain18_second hp ht)
    he.2 (fun _ ht => scalechain18_result hp ht)

theorem scalecompact18_result (hp : ScaleSmooth18 p) (hl : Tendsto p atTop (𝓝 L)) :
    ContDiff ℝ 1 (scalecompact18E p L) ∧ ContDiff ℝ 1 (deriv (scalecompact18E p L)) ∧
    deriv (scalecompact18E p L) 1 = 0 ∧ deriv (deriv (scalecompact18E p L)) 1 = 0 := by
  obtain ⟨hf,he⟩ := scalecompact18_first hp hl
  obtain ⟨hg,hb⟩ := scalecompact18_second hp
  rw [he,hb]
  exact ⟨hf,hg,if_neg (lt_irrefl _),if_neg (lt_irrefl _)⟩

end Selection
