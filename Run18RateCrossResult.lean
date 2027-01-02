import Run18RateCrossValue

/-! Approximation for the gap between any two equal-follower branches. The log ratio uses the corrected mass while the outside factor uses the original entropy coordinate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratecross18_factor (hn : 0 < n) (hl : 0 < l) (hm : 0 < ratedil18M u h)
    (hd : 0 < ratedil18D u) :
    ratecross18V n u h - ratecross18V l u h =
      trcross18A n l * centerlaw18M u h * (log (ratedil18M u h) - log (rung18Cut n l)) := by
  calc
    _ = ratedil18D u * (tailtay18C * (ratedil18M u h * (rung18P (ratedil18M u h) n+1)) -
        tailtay18C * (ratedil18M u h * (rung18P (ratedil18M u h) l+1))) := by
      unfold ratecross18V
      ring
    _ = _ := by
      rw [trcross18_factor hn hl hm]
      simp only [ratedil18M]
      field_simp

theorem ratecross18_result (n l : ℕ) [NeZero n] [NeZero l] (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => (trcross18Gap n l (b i) (f i) -
      trcross18A n l * centerlaw18M (b i) (f i) *
        (log (ratedil18M (b i) (f i)) - log (rung18Cut n l))) /
      ratescale18R (b i)) F (𝓝 0) := by
  have ht := (ratecross18_value n hp hb hf).sub (ratecross18_value l hp hb hf)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [(rateshape18_m hb hf).eventually (lt_mem_nhds hp),
    (ratedil18_d hb).eventually (lt_mem_nhds zero_lt_one)] with i hm hd
  rw [← ratecross18_factor (NeZero.pos n) (NeZero.pos l) hm hd,trcross18Gap,← sub_div]
  ring

end Selection
