import Run18ScoreCenterMargin
import Run18ScoreLimitResult

/-! Exact eventual equality of positive followers when the largest scaled follower converges to a point in the open unit interval. The stationary prices can vary freely. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem scorecenter18_result {P V : ι → Fin n → ℝ} {I J : ι → Fin n} {b : ι → ℝ}
    (hn : 3 ≤ n) (hb : Tendsto b F (𝓝[>] 0))
    (hi : Tendsto (fun s => P s (I s)) F (𝓝 1))
    (hs : ∀ᶠ s in F, PriceSolution (1+b s) (f s) (P s) (V s) ∧
      BandTest18Pair (P s) (1+b s) (f s) (I s) (J s))
    (hd : d ∈ Ioo 0 1)
    (hj : Tendsto (fun s => P s (J s) / centerlaw18R (b s)) F (𝓝 d)) :
    ∀ᶠ s in F, ∀ k, k ≠ I s → 0 < P s k → P s k = P s (J s) := by
  obtain ⟨hp,ht⟩ := scorecenter18_margin hb hi hj hd
  refine scorelim18_result (Z:=fun s => -log (P s (J s))) hn hb hi hs ?_ hp ht
  filter_upwards [hs] with s H
  have hu : P s (I s) ≤ 1 := by
    rw [← H.1.law.2]
    exact Finset.single_le_sum (f:=P s) (fun k _ => H.1.law.1 k) (Finset.mem_univ _)
  refine ⟨neg_pos.mpr (log_neg H.2.pos (H.2.lt.trans_le hu)),?_⟩
  rw [neg_neg,exp_log H.2.pos]

end Selection
