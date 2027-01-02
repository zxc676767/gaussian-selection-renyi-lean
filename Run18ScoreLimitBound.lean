import Run18ScoreLimitError
import Run18ScoreMeanResult
import Run18BandTestChoose
import Run18LowBandScore

/-! The actual price gap times the score is bounded above by the binary quantile expression at the observed probability, plus an explicit vanishing error. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scorelim18_bound (hs : PriceSolution a h p v) (ha : 1 < a)
    (hn : 3 ≤ n) (H : BandTest18Pair p a h i j)
    (hz : 0 < z) (hp : p j = exp (-z)) (he : v i - v j = x) :
    x * gaussianM p v (-v j) ≤ scorelim18P z + scorelim18R n x := by
  have hi := H.pos.trans H.lt
  have hne : i ≠ j := fun hij => H.lt.ne (congrArg p hij.symm)
  have hx := (sub_pos.mpr (hs.ordered ha H.pos H.lt)).trans_eq he
  have hm := hs.scoremean18_result ha hi H.pos hne H.rest he
  have ho := (hs.scoreodds18_result ha hi H.pos hne H.rest he).2
  have ht := scorelim18_cap hx.le hz (hp.symm.trans_le ho)
  have hl := hs.lowband18_score ha hn H.pos H.lt H.rest
  rw [he] at hl
  have hb : 0 ≤ x*(n:ℝ)*exp (4-x) := by positivity
  unfold scorelim18R
  linarith only [ht,mul_le_mul_of_nonneg_left hm hx.le,mul_le_mul_of_nonneg_left hl hb]

end Selection
