import Run18PeakCutEnds
import Run18PeakSingleResult

/-! The supremum of equal-tail wins determines every maximizing shape off the cut, without any assumption about which shape wins at the cut itself. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

structure PeakCut18Shape (c : ℕ) (u s : ℝ) : Prop where
  interior : s ∈ Ioo 0 (log 2)
  below : ∀ x ∈ Ioo 0 s, peakpin18Flat c u x ∧ ¬ peakpin18Split c u x ∧
    Peak18Exact (c+1+1) (1+u) x
  above : ∀ y ∈ Ioc s (log 2), peakpin18Split c u y ∧ ¬ peakpin18Flat c u y ∧
    ordsplit18All c u y

theorem peakcut18_shape (hc : 1 ≤ c) (hu : 0 < u) (ho : peaksingle18Order c u)
    (he : (peakcut18Set c u).Nonempty)
    (hb : ∀ h ∈ peakcut18Set c u, h ≤ log 2 / 2) :
    PeakCut18Shape c u (peakcut18H c u) := by
  have h1 : BddAbove (peakcut18Set c u) := ⟨_,hb⟩
  have h2 : peakcut18H c u < log 2 :=
    (csSup_le he hb).trans_lt (half_lt_self (log_pos (by norm_num)))
  obtain ⟨h,hh⟩ := he
  have hp := hh.1.1.trans_le (le_csSup h1 hh)
  have ha := lt_add_of_pos_right (1:ℝ) hu
  refine ⟨⟨hp,h2⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup (show (peakcut18Set c u).Nonempty from ⟨h,hh⟩) hx.2
    have hn : ¬ peakpin18Split c u x := fun hs => ho x y hx.1 hxy hy.1.2 hs hy.2
    have hx' : x ∈ Ioo 0 (log 2) := ⟨hx.1,hx.2.trans h2⟩
    have hx'' : x ∈ Ioc 0 (log 2) := ⟨hx'.1,hx'.2.le⟩
    refine ⟨(peakpin18_exists hc hu hx'').resolve_right hn,hn,
      ordflat18_exact (by omega) ha hx' ?_⟩
    intro p H
    exact (ordmax18_options hc ha hx'' H).resolve_right fun ht => hn ⟨p,H,ht⟩
  intro y hy
  have hy' : y ∈ Ioc 0 (log 2) := ⟨hp.trans hy.1,hy.2⟩
  have hn : ¬ peakpin18Flat c u y := fun hs => not_le_of_gt hy.1 (le_csSup h1 ⟨hy',hs⟩)
  refine ⟨(peakpin18_exists hc hu hy').resolve_left hn,hn,?_⟩
  intro p H
  exact (ordmax18_options hc ha hy' H).resolve_left fun ht => hn ⟨p,H,ht⟩

end Selection
