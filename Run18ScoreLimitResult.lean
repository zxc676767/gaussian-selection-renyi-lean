import Run18ScoreLimitTest
import Run18ScoreLimitEscape

/-! An eventual positive limiting margin suffices to exclude coalescence. No lower bound on the separation of distinct followers is required. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem scorelim18_result {P V : ι → Fin n → ℝ} {I J : ι → Fin n} {b Z : ι → ℝ}
    (hn : 3 ≤ n) (hb : Tendsto b F (𝓝[>] 0))
    (hi : Tendsto (fun s => P s (I s)) F (𝓝 1))
    (hs : ∀ᶠ s in F, PriceSolution (1+b s) (f s) (P s) (V s) ∧
      BandTest18Pair (P s) (1+b s) (f s) (I s) (J s))
    (hz : ∀ᶠ s in F, 0 < Z s ∧ P s (J s) = exp (-(Z s)))
    (hd : 0 < d)
    (ht : Tendsto (fun s => scorelim18T (b s) (log (P s (I s)/P s (J s))) -
      scorelim18P (Z s)) F (𝓝 d)) :
    ∀ᶠ s in F, ∀ k, k ≠ I s → 0 < P s k → P s k = P s (J s) := by
  have hx := scorelim18_escape (V:=V) (J:=J) (f:=fun s => 1+b s) (g:=f) hi
    (hs.mono fun s h => ⟨h.1,h.2.pos.trans h.2.lt,h.2.pos,
      fun he => h.2.lt.ne (congrArg (P s) he.symm)⟩)
  have hr := (scorelim18_decay n).comp hx
  have hh := ht.sub hr
  rw [sub_zero] at hh
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hs,hz,hh.eventually (lt_mem_nhds hd)] with s hu H hz' he
  exact fun k => H.1.scorelim18_test hu hn H.2 hz'.1 hz'.2 (sub_pos.mp he).le (k:=k)

end Selection
