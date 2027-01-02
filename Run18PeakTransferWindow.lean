import Run18PeakReachLaw
import Run18PeakMoveWindow

/-! A common interval around the positive limit supplies the enlarged comparison windows even as the inner endpoints coalesce. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}
variable {w d : ℝ} {W X Y : ι → ℝ}

theorem PeakReach18Data.window (H : PeakReach18Data P I J b f F m t)
    (hx : Tendsto X F (𝓝 t)) (hy : Tendsto Y F (𝓝 t)) (he : ∀ᶠ k in F, X k < Y k) :
    ∀ᶠ k in F, Sec18Window (peakmove18V (P k) (I k) (J k) (b k)) (tailcurve18U 1 (b k))
      (trscale18R 1 (b k)) (trscale18B (t/2) (b k)) (X k) (Y k) (trscale18J (b k)) := by
  have ha := hx.sub (trscale18_shift H.ord)
  have ht := hy.add (trscale18_shift H.ord)
  rw [sub_zero] at ha
  rw [add_zero] at ht
  have hl := H.total.sub ((centerlaw18_zero H.ord).mul_const (t+1))
  rw [zero_mul,sub_zero] at hl
  filter_upwards [H.valid,(tendsto_nhdsWithin_iff.mp H.ord).2,
    (tendsto_nhdsWithin_iff.mp H.ord).1.eventually (gt_mem_nhds zero_lt_one),
    (centerlaw18_escape H.ord).eventually (eventually_gt_atTop 0),
    tailcurve18_range 1 (half_pos H.pos) (t+1) H.ord,he,
    ha.eventually (lt_mem_nhds (half_lt_self H.pos)),
    ht.eventually (gt_mem_nhds (lt_add_one t)),
    hl.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with k h hu hs hk hr hh hx' hy' h1
  exact peakmove18_window h.2.2.2 h.1 hu (le_of_lt hs) hk (half_pos H.pos)
    hr (le_of_lt h1) hh (le_of_lt hx') (le_of_lt hy')

end Selection
