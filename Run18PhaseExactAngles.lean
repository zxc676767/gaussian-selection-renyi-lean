import Run18AngleTableResult
import Run18PhaseLimitResult

/-! An uncut integral count and the ranked candidate angles. The floor is exact, including an empty row. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}
variable {g : ℝ → ℝ}

def phaseexact18N (k l m : ℕ) (α h : ℝ) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (fun x => (∫ t in x..1, phasearc18R (scaletable18F k l m α h) t) - 1)

def phaseexact18Angles (k l m : ℕ) (α h : ℝ) : Finset ℝ :=
  if l = 0 then {1/2}
  else (Finset.range ⌊phaseexact18N k l m α h⌋₊).image
    (fun j => phaserank18At (scaletable18F k l m α h) (j+1))

theorem phaseexact18_n (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    phaseexact18N k l m α h = ({t : ℝ | Orbit11Root k l m α h t}.ncard : ℝ) :=
  (phaselimit18_result ha hr hk hl hm lo hi).2.limUnder_eq

theorem phaseexact18_number (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ⌊phaseexact18N k l m α h⌋₊ = scaletable18N k l m α h := by
  rw [phaseexact18_n ha hr hk hl hm lo hi,Nat.floor_natCast,scaletable18_n ha hk hm lo hi,
    phaseall18_n ha hr hk hl hm lo hi,rootdirect18_count ha hr hk hl hm lo hi]

theorem phaseexact18_angles (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) :
    phaseexact18Angles k l m α h = scaletable18Angles k l m α h := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [phaseexact18Angles,scaletable18Angles]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  simp only [phaseexact18Angles,scaletable18Angles,phaseexact18_number ha hr hs.2.1 hl hm lo hi]

end Selection
