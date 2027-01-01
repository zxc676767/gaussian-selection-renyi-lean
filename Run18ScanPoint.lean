import Run18ScanTau
import Run18BarrierLimit
import Run18BarrierWindow

/-! Necessary tests at order tau itself. The witness at entropy
log 2 suffices for the sharp leading constant from below. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n]

theorem scan18_race (hn : 2 < n) : Barrier18Race n (ray18Tau n) := by
  have hh : log 2 ∈ Ioo (0:ℝ) (log n) :=
    ⟨log_pos (by norm_num),log_lt_log (by norm_num) (by exact_mod_cast hn)⟩
  obtain ⟨p,hp,h⟩ := (ray18_phase hn).2.2.1 _ hh
  exact ⟨p,hp.1,hp.2.1,h,hp.2.2⟩

theorem scan18_lower (hn : 2 < n) {z : ℝ} (hz : 0 ≤ z) :
    barrier18Cut (barrier18K (n-1)) z < ray18Tau n-1 :=
  barrier18_necessary hn (ray18_positive hn) (scan18_race hn) hz

theorem scan18_reciprocal {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 1/(ray18Tau (j+3)-1) < barrier18Main (j+3) + ε := by
  have he := (tendsto_add_atTop_nat 2).eventually (barrier18_asymptotic hε)
  filter_upwards [he] with j hj
  exact hj _ (ray18_positive (by omega : 2 < j+3)) (scan18_race (by omega : 2 < j+3))

end Selection
