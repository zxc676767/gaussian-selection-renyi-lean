import Fill15Strict
import List12Pure

/-! Above the last support entropy every global minimum has full support. The minimum is the smaller of the two endpoint widths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem roothigh18_minimum [NeZero n] (ha : 1 < α) (hn : 2 ≤ n)
    (hl : log ↑(n-1 : ℕ) < h) (hr : h < log n) :
    orbit11Answer false n α h = min
      (orbit11Track 1 0 (n-1) α h (1/2)) (orbit11Track (n-1) 0 1 α h (1/2)) := by
  have hh : 0 ≤ h := (Real.log_nonneg (show (1:ℝ) ≤ ↑(n-1 : ℕ) by
    exact_mod_cast (show 1 ≤ n-1 by omega))).trans hl.le
  obtain ⟨p,hp⟩ := orbit11_min_achieved (n := n) ha ⟨hh,hr.le⟩
  have H : List12PureHyp n α h := fun _ => gaussian15_global ha
  obtain ⟨hs,he⟩ := list12_pure_hit H ha hp
  obtain ⟨hpos,hle,_⟩ := list12_entry.mp hs
  have hsize : (positiveSupport p).card = n := by
    by_contra hne
    have hlt := entropy_le_log_support hp.1 ha
    rw [hp.2.1] at hlt
    have hle' : (positiveSupport p).card ≤ n-1 := by omega
    exact hl.not_le (hlt.trans (Real.log_le_log (Nat.cast_pos.mpr hpos)
      (Nat.cast_le.mpr hle')))
  rw [hsize,list12Endpoints,if_neg hr.ne,if_pos hl] at he
  exact he.symm

end Selection
