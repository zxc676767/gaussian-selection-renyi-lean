import Run18PhaseVertexUnique
import Orbit11Arc
import Orbit11Strip

/-! The two survivors are the strict two-level vertex below the anchor and the uniform block at equality. -/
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

def phasevertex18X (k l : ℕ) (α h : ℝ) :=
  if h = log ↑(k+l : ℕ) then (↑(k+l : ℕ) : ℝ)⁻¹
  else orbit11A k 0 l (1/2) (orbit11Radius k 0 l α h (1/2))

def phasevertex18Y (k l : ℕ) (α h : ℝ) :=
  if h = log ↑(k+l : ℕ) then (↑(k+l : ℕ) : ℝ)⁻¹
  else orbit11C k 0 l (1/2) (orbit11Radius k 0 l α h (1/2))

def phasevertex18W (k l : ℕ) (α h : ℝ) :=
  if h = log ↑(k+l : ℕ) then orbit11UniformWidth (k+l)
  else orbit11Track k 0 l α h (1/2)

theorem phasevertex18_targets (ha : 1 < α) (hk : 0 < k) (hl : 0 < l)
    (lo : log k < h) (hh : h ≤ log ↑(k+l : ℕ)) :
    PhaseVertex18Pair k l α h (phasevertex18X k l α h) (phasevertex18Y k l α h) := by
  rcases hh.eq_or_lt with he|he
  · rw [phasevertex18X,phasevertex18Y,if_pos he,if_pos he]
    have ht : 0 < ((k+l : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨(inv_pos.mpr ht).le,le_rfl,?_,?_⟩
    · rw [← add_mul,← Nat.cast_add,mul_inv_cancel₀ ht.ne']
    rw [← add_mul,← Nat.cast_add,← one_div,he]
    exact equiprobablePower ht α
  rw [phasevertex18X,phasevertex18Y,if_neg he.ne,if_neg he.ne]
  have S : Orbit11Shape k 0 l (1/2) := ⟨hk,hl,by norm_num,by norm_num⟩
  have hs := S.scale ha lo (by simpa using he)
  obtain ⟨hc,hb,ha'⟩ := S.ordered hs.1
  refine ⟨hc.le,(hb.trans ha').le,?_,?_⟩
  · simpa only [Nat.cast_zero,zero_mul,add_zero] using S.total (orbit11Radius k 0 l α h (1/2))
  simpa only [orbit11Power,Nat.cast_zero,zero_mul,add_zero] using hs.2

end Selection
