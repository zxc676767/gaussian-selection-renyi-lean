import ZoneFull
import ZoneIndices

/-! The first 31 rows are
closed real arithmetic targets with 8193 entries each. -/
noncomputable section
open Set Real
namespace Selection

def zoneCoeff31 : Prop := ∀ i : Fin 31, ZoneRow i.castSucc

theorem zone_work_of_positive {b : ℝ} {xs : List (ℝ × ℝ)} {y : ℝ}
    (h : ∀ j ∈ zoneWork b xs, 0 < zoneB j y) :
    let G := momentZoneG gridRate
    zoneChecks (fun a => zoneEntry G y (millsL (a-y))) (zoneExit G y) b xs := by
  induction xs generalizing b with
  | nil => exact h (.tail b) (by simp [zoneWork])
  | cons pair xs ih =>
    obtain ⟨a,c⟩ := pair
    rw [zoneWork] at h
    exact ⟨h (.line (some a) b) (by simp),h (.line (some a) c) (by simp),
      ih (b := c) fun j hj => h j (by simp [hj])⟩

theorem zone_tail_index : zoneJobAt ⟨31,by decide⟩ = .tail 3.50 := by rfl

theorem zone_row_positive (i : Fin 32) (h : ZoneRow i)
    {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) : 0 < zoneB (zoneJobAt i) y := by
  have hl (k : ℕ) (hk : k ≤ 8192) : (1:ℝ)/10^18 ≤ zoneNormalized (zoneJobAt i) k :=
    h ⟨k,Nat.lt_succ_of_le hk⟩
  have hm : (1:ℝ)/10^18 ≤ zoneBern 8192 (zoneNormalized (zoneJobAt i)) ((1+y/3)/2) :=
    zone_bern (by linarith [hy.1]) (by linarith [hy.2]) hl
  have he := (abs_lt.mp (zone_accuracy (zoneJobAt_mem i) hy)).2
  linarith only [he,hm,show (1:ℝ)/10^22 < 1/10^18 by norm_num]

end Selection
