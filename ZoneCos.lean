import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The half-grid trigonometric sum and the discrete orthogonality
relation with the constant column normalised separately. -/
noncomputable section
open Real
namespace Selection

def zoneAngle (N j : ℕ) : ℝ := (2*(j:ℝ)+1)*π/(2*(N:ℝ))

def zoneScale (i : ℕ) : ℝ := if i=0 then 1 else 2

theorem zone_cos_sum {N l : ℕ} (hl : 0 < l) (hu : l < 2*N) :
    (∑ j ∈ Finset.range N, cos ((l:ℝ)*zoneAngle N j)) = 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl' : (l:ℝ) < 2*(N:ℝ) := by exact_mod_cast hu
  let δ := (l:ℝ)*π/(2*(N:ℝ))
  have hd : 0 < sin δ := by
    apply sin_pos_of_pos_of_lt_pi
    · unfold δ
      positivity
    unfold δ
    rw [div_lt_iff₀ (by positivity : 0 < 2*(N:ℝ)),mul_comm π]
    exact mul_lt_mul_of_pos_right hl' pi_pos
  have hs (n : ℕ) : 2*sin δ * (∑ j ∈ Finset.range n, cos ((l:ℝ)*zoneAngle N j)) =
      sin (2*(n:ℝ)*δ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih]
      have ha : 2*((n.succ:ℕ):ℝ)*δ = (l:ℝ)*zoneAngle N n + δ := by
        unfold δ zoneAngle
        rw [Nat.cast_succ]
        ring
      have hb : 2*(n:ℝ)*δ = (l:ℝ)*zoneAngle N n - δ := by
        unfold δ zoneAngle
        ring
      rw [ha,hb,sin_add,sin_sub]
      ring
  have ht := hs N
  have he : 2*(N:ℝ)*δ = (l:ℝ)*π := by
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  rw [he,sin_nat_mul_pi] at ht
  exact (mul_eq_zero.mp ht).resolve_left (mul_pos two_pos hd).ne'

theorem zone_cos_product {N i k : ℕ} (h : k ≤ i) :
    2 * (∑ j ∈ Finset.range N, cos ((i:ℝ)*zoneAngle N j) *
        cos ((k:ℝ)*zoneAngle N j)) =
      (∑ j ∈ Finset.range N, cos (((i+k:ℕ):ℝ)*zoneAngle N j)) +
      (∑ j ∈ Finset.range N, cos (((i-k:ℕ):ℝ)*zoneAngle N j)) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add,Nat.cast_sub h,add_mul,sub_mul,cos_add,cos_sub]
  ring

theorem zone_cos_off {N i k : ℕ} (hi : i < N) (hk : k < i) :
    (∑ j ∈ Finset.range N, cos ((i:ℝ)*zoneAngle N j) * cos ((k:ℝ)*zoneAngle N j)) = 0 := by
  have h := zone_cos_product (N := N) hk.le
  rw [zone_cos_sum (by omega : 0 < i+k) (by omega : i+k < 2*N),
    zone_cos_sum (by omega : 0 < i-k) (by omega : i-k < 2*N)] at h
  linarith only [h]

theorem zone_orth {N i k : ℕ} (hi : i < N) (hk : k < N) :
    zoneScale i * (∑ j ∈ Finset.range N, cos ((i:ℝ)*zoneAngle N j) *
      cos ((k:ℝ)*zoneAngle N j)) = if i=k then (N:ℝ) else 0 := by
  rcases lt_trichotomy k i with h|h|h
  · rw [if_neg h.ne',zone_cos_off hi h,mul_zero]
  · subst k
    rw [if_pos rfl]
    by_cases hz : i = 0
    · subst i
      simp [zoneScale]
    rw [zoneScale,if_neg hz,zone_cos_product (le_refl i),
      zone_cos_sum (by omega : 0 < i+i) (by omega : i+i < 2*N)]
    simp
  rw [if_neg h.ne]
  simp_rw [mul_comm (cos ((i:ℝ)*zoneAngle N _))]
  rw [zone_cos_off hk h,mul_zero]

end Selection
