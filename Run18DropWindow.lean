import Run18DropLevels
import Run18DropUpper

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def Drop18Accurate (b ε : ℝ) :=
  ∀ (n : ℕ) [NeZero n] (h : ℝ) (p : Fin n → ℝ), 0 < h →
    Orbit11Opt false (1+b) h p → law18Error p b h < ε

structure Drop18Window (b ε : ℝ) : Prop where
  pos : 0 < b
  err : 0 < ε
  early : 0 < rare18H b
  late : rare18H b < drop18H
  left : ∀ n, apex18Goal n b (rare18H b) = min (floor18U n b) dagger18Z
  right : max (floor18T b drop18H) (crest18U (max (rare18T b drop18H) 0)) < floor18Z + ε
  fits : Drop18Accurate b ε

variable {b ε : ℝ} {n : ℕ} [NeZero n] {p q : Fin n → ℝ}

theorem drop18_ready (he : 0 < ε) : ∀ᶠ b in 𝓝[>] (0:ℝ), Drop18Window b ε := by
  have hh := (tendsto_order.mp drop18_finish).2 _ (lt_add_of_pos_right floor18Z he)
  filter_upwards [self_mem_nhdsWithin,drop18_start,hh,law18_uniform he]
    with b hb hs ht hu using ⟨hb,he,hs.1,hs.2.1,hs.2.2,ht,hu⟩

theorem Drop18Window.lower (s : Drop18Window b ε)
    (hp : Orbit11Opt false (1+b) (rare18H b) p)
    (hq : Orbit11Opt false (1+b) drop18H q) :
    drop18L (floor18U n b) - 3*ε < 2*b*log (drop18Ratio p q) := by
  have hl := (abs_lt.mp (s.fits n _ _ s.early hp)).1
  have hr := (abs_lt.mp (s.fits n _ _ drop18_mid.1 hq)).2
  rw [s.left] at hl
  have hm : apex18Goal n b drop18H ≤ min (floor18U n b) floor18Z + ε := by
    unfold apex18Goal
    rw [←min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right s.err.le) s.right.le
  rw [(drop18_ratio hp.1 hq.1 b).2,drop18L]
  linarith only [hl,hr,hm]

end Selection
