import Run18EnvelopeInverse
import Seed18Positive

/-! Exact half-open level sets of the integer-valued inverse. A size
can be skipped. In that case the corresponding interval is empty. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {b a : ℝ} {d : ℕ}

theorem envelope18_not_two (hb : 0 < b) : atlas18Base b ≠ 2 := by
  intro h
  have hs := (atlas18_greatest hb).1
  rw [h] at hs
  obtain ⟨x,hx,_⟩ := (atlas18_test (show 1 ≤ 1 from le_rfl)).mp hs
  simp only [Nat.cast_one,log_one,mem_Ioc] at hx
  exact hx.1.not_le hx.2

theorem envelope18_first (hb : 0 < b) :
    atlas18Base b = 1 ↔ envelope18Tail 2 < b := by
  have hp := (atlas18_bounds hb).1
  have hn := envelope18_not_two hb
  rw [←not_le,←envelope18_inverse le_rfl hb]
  omega

theorem envelope18_steps (hb : 0 < b) (hd : 2 ≤ d) :
    atlas18Base b = d+1 ↔ b ∈ Ioc (envelope18Tail (d+1)) (envelope18Tail d) := by
  rw [mem_Ioc,←not_le,←envelope18_inverse (by omega : 2 ≤ d+1) hb,
    ←envelope18_inverse hd hb]
  omega

theorem envelope18_anti (hb : 0 < b) (ha : b ≤ a) : atlas18Base a ≤ atlas18Base b := by
  have hp := hb.trans_le ha
  by_cases he : atlas18Base b = 1
  · exact (((envelope18_first hp).mpr (((envelope18_first hb).mp he).trans_le ha)).trans he.symm).le
  have hd : 2 ≤ atlas18Base b := by have := (atlas18_bounds hb).1;omega
  by_contra! hx
  exact (lt_irrefl _) ((envelope18_inverse hd hb).mpr
    (ha.trans ((envelope18_inverse hd hp).mp hx)))

end Selection
