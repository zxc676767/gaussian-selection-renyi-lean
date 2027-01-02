import TwoLevelProfile

/-! Identification of the ordered two-group limit by total mass and power, including the uniform endpoint and a vanishing last value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
variable {r : ℕ}

def PhaseVertex18Pair (k l : ℕ) (α h a b : ℝ) :=
  0 ≤ b ∧ b ≤ a ∧ (k:ℝ)*a + l*b = 1 ∧
    (k:ℝ)*a^α + l*b^α = exp ((1-α)*h)

theorem phasevertex18_reduce (hk : 0 < k) (hl : 0 < l) (hp : PhaseVertex18Pair k l α h a b) :
    (k:ℝ)*a ∈ Icc ((k:ℝ)/(k+l)) 1 ∧ twoPower k l α (k*a) = exp ((1-α)*h) := by
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hL : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  obtain ⟨hb,he,hs,hp⟩ := hp
  refine ⟨⟨(div_le_iff₀ (add_pos hK hL)).mpr ?_,?_⟩,?_⟩
  · have hu := mul_le_mul_of_nonneg_left he hL.le
    have hv : 1 ≤ a*(k+l) := by linarith
    calc
      (k:ℝ) = k*1 := (mul_one _).symm
      _ ≤ k*(a*(k+l)) := mul_le_mul_of_nonneg_left hv hK.le
      _ = _ := (mul_assoc _ _ _).symm
  · linarith only [hs,mul_nonneg hL.le hb]
  have ht : (1-(k:ℝ)*a)/l = b := (div_eq_iff hL.ne').mpr (by linarith)
  rw [twoPower,ht,mul_div_cancel_left₀ _ hK.ne']
  exact hp

theorem phasevertex18_unique (ha : 1 < α) (hk : 0 < k) (hl : 0 < l)
    (hp : PhaseVertex18Pair k l α h a b) (hq : PhaseVertex18Pair k l α h x y) :
    a = x ∧ b = y := by
  obtain ⟨hp',he⟩ := phasevertex18_reduce hk hl hp
  obtain ⟨hq',hf⟩ := phasevertex18_reduce hk hl hq
  have ht := (twoPower_strict hk hl ha).injOn hp' hq' (he.trans hf.symm)
  have hs : (l:ℝ)*b = l*y := by linarith only [ht,hp.2.2.1,hq.2.2.1]
  exact ⟨mul_left_cancel₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ)).ne' ht,
    mul_left_cancel₀ (Nat.cast_pos.mpr hl : 0 < (l:ℝ)).ne' hs⟩

end Selection
