import ZoneQAffine
import ZoneMesh
import ZoneLedger
import RingPanel

/-! Restriction to any suffix of the same mesh of 55 panels. -/
noncomputable section
open Set
namespace Selection

def zoneIndex (c : ℝ) : ℕ := by
  classical
  exact if h : ZoneMark c then h.2.choose else 55

theorem zone_index {c : ℝ} (h : ZoneMark c) :
    zoneIndex c ≤ 55 ∧ zoneZ (zoneIndex c) = c := by
  classical
  unfold zoneIndex
  rw [dif_pos h]
  exact h.2.choose_spec

theorem zone_mesh_strict {i j : ℕ} (h : i < j) (hj : j ≤ 55) : zoneZ i < zoneZ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := (zone_segment (i := j) (by omega)).1
    rcases (Nat.le_of_lt_succ h).eq_or_lt with he|hl
    · rwa [he]
    exact (ih hl (by omega)).trans hs

theorem zone_index_at {i : ℕ} {c : ℝ} (h : ZoneMark c) (hi : i ≤ 55) (hc : zoneZ i = c) :
    zoneIndex c = i := by
  obtain ⟨hn,he⟩ := zone_index h
  rcases lt_trichotomy (zoneIndex c) i with hl|hl|hl
  · exact False.elim ((zone_mesh_strict hl hi).ne (he.trans hc.symm))
  · exact hl
  exact False.elim ((zone_mesh_strict hl hn).ne (hc.trans he.symm))

def zoneSchedule (w x : Fin 64 → ℝ) (c : ℝ) : ZonePlan :=
  let z := fun i => zoneZ (zoneIndex c + i)
  ⟨55-zoneIndex c,z,fun i j => (z (i+1)-z i)/2*w j,
    fun i j => (z (i+1)-z i)/2*x j + (z (i+1)+z i)/2⟩

def ZonePieces (G : ℝ → ℝ) : Prop :=
  ∀ k < 384, ∀ i < 55,
    let y := 3*Real.cos (zoneAngle 384 k)
    ∀ f ∈ ({zoneRawF G y,zoneRawM G y,zoneRawQ G y} : Set (ℝ → ℝ)),
      RingExtension (zoneZ i) (zoneZ (i+1)) (7/2) (10^6) f

variable {w x : Fin 64 → ℝ} {c : ℝ} {G : ℝ → ℝ}

theorem zoneSchedule_valid (h : ZoneQBase w x) (hc : ZoneMark c) :
    (zoneSchedule w x c).Valid c := by
  have he := zone_index hc
  refine ⟨hc.1,he.2,?_,?_⟩
  · change zoneZ (zoneIndex c + (55-zoneIndex c)) = 20
    rw [Nat.add_sub_of_le he.1,zoneZ_last]
  intro i hi
  change i < 55-zoneIndex c at hi
  have hs := zone_segment (i := zoneIndex c + i) (by omega)
  exact zoneQ_affine h hs.1 hs.2

theorem zoneSchedule_accurate (h : ZoneQBase w x) (hc : ZoneMark c) (hp : ZonePieces G)
    {k : ℕ} (hk : k < 384) :
    (zoneSchedule w x c).Accurate G c (3*Real.cos (zoneAngle 384 k)) := by
  refine ⟨zoneSchedule_valid h hc,?_⟩
  intro i hi f hf
  change i < 55-zoneIndex c at hi
  have hlt : zoneIndex c + i < 55 := by omega
  exact (hp k hk _ hlt f hf).panel (zone_segment hlt).1

end Selection
