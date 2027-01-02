import Run18PhaseHalfRank
import Run18PhaseHalfBetween
import Run18PhaseExactResult

/-! The pairing bound applies to optimizers on either path and is expressed using the exact unrounded count from the phase integral. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory
variable {v y : ℝ}

theorem phasehalf18_size (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    (rootdirect18Row k l m α h).card = ⌊phaseexact18N k l m α h⌋₊ := by
  have he : {u : ℝ | Orbit11Root k l m α h u} = (rootdirect18Row k l m α h : Set ℝ) :=
    Set.ext fun _ => (rootdirect18_triple ha hr hk hl hm lo hi).symm
  rw [phaseexact18_n ha hr hk hl hm lo hi,he,Set.ncard_coe_Finset,Nat.floor_natCast]

theorem phasehalf18_winners [NeZero n] (ha : 1 < α)
    (hs : Orbit11Strip upper n k l m h) (hl : 0 < l) :
    (rootmoment18Angles α hs).card ≤ (⌊phaseexact18N k l m α h⌋₊ + 1) / 2 := by
  classical
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  have hk := hs.2.1
  rw [← phasehalf18_size ha hr hk hl hm lo hi]
  apply phasehalf18_card (Finset.filter_subset _ _)
  intro x hx y hy hxy
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hq⟩ := Finset.mem_filter.mp hy
  have hrx := (rootdirect18_triple ha hr hk hl hm lo hi).mp hx
  have hry := (rootdirect18_triple ha hr hk hl hm lo hi).mp hy
  have he := ((rootmoment18_opt ha hs hx).mpr hp).trans ((rootmoment18_opt ha hs hy).mpr hq).symm
  obtain ⟨t,ht,hR⟩ := phasehalf18_between ha hk hl hm lo hi
    ⟨hrx.shape.middle,hrx.shape.bound⟩ ⟨hry.shape.middle,hry.shape.bound⟩ hxy he
  exact ⟨t,(rootdirect18_triple ha hr hk hl hm lo hi).mpr hR,ht⟩

end Selection
