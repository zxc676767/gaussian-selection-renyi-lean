import Run18RateCrossResult
import Run18TraceCrossLimits

/-! At a tie between two genuine widths the logarithmic displacement of the rescaled mass is negligible, since the gap factor is strictly positive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratetie18_gap (he : tailbr18W n (1+u) h = tailbr18W l (1+u) h) :
    trcross18Gap n l u h = 0 := by
  rw [trcross18Gap,tailcurve18Z,tailcurve18Z,he,sub_self]

theorem ratetie18_log (hn : 0 < n) (hl : n < l) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ht : ∀ᶠ i in F, tailbr18W n (1+b i) (f i) = tailbr18W l (1+b i) (f i)) :
    Tendsto (fun i => (log (ratedil18M (b i) (f i)) - log (rung18Cut n l)) /
      ratescale18R (b i)) F (𝓝 0) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero l := ⟨(hn.trans hl).ne'⟩
  have ha := trcross18_pos hn hl
  have hz := (ratecross18_result n l hp hb hf).neg.div (hf.const_mul (trcross18A n l))
    (mul_pos ha hp).ne'
  rw [neg_zero,zero_div] at hz
  apply hz.congr'
  filter_upwards [ht,hf.eventually (lt_mem_nhds hp)] with i hi hm
  have he : 0 < centerlaw18M (b i) (f i) := hm
  simp only [Pi.div_apply,ratetie18_gap hi,zero_sub,neg_div,neg_neg]
  rw [div_right_comm,mul_div_cancel_left₀ _ (mul_pos ha he).ne']

end Selection
