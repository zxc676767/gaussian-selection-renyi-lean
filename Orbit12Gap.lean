import Orbit12Price
import Orbit12Anchor

/-! At a uniquely winning uniform law, the old lower width profile
has arbitrarily large one-sided slope in the power-sum deficit. -/
noncomputable section
open Real Set SharpGap
namespace Selection

variable {n k : ℕ} {α h x z M : ℝ} {p : Fin n → ℝ}

def orbit12Base (k : ℕ) (α : ℝ) := exp ((1-α) * log k)

theorem orbit12_base (k : ℕ) (α : ℝ) (hk : 0 < k) :
    orbit12Base k α = (k:ℝ)*((k:ℝ)⁻¹)^α := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  calc
    _ = exp (log k) * exp (log (k:ℝ)⁻¹ * α) := by
      rw [←exp_add,log_inv,orbit12Base]
      congr 1
      ring
    _ = _ := by rw [exp_log hk',rpow_def_of_pos (inv_pos.mpr hk')]

theorem TwoMass.deficit12 (T : TwoMass p k 1 x z) (hp : Law p)
    (ha : 1 < α) (hk : 0 < k) :
    orbit12Base k α - ∑ i, p i ^ α ≤ α*orbit12Base k α*z := by
  have h0 : α ≠ 0 := by linarith only [ha]
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have he := T.total.mp hp
  rw [Nat.cast_one,one_mul] at he
  have hx : x = (k:ℝ)⁻¹ * (1-z) := by
    apply mul_left_cancel₀ hk'.ne'
    rw [←mul_assoc,mul_inv_cancel₀ hk'.ne',one_mul]
    linarith only [he]
  have hz : 0 ≤ 1-z := by linarith only [he,mul_pos hk' T.px]
  have hb := one_add_mul_self_le_rpow_one_add
    (show (-1:ℝ) ≤ -z by linarith only [hz]) ha.le
  rw [←sub_eq_add_neg] at hb
  have ht := mul_le_mul_of_nonneg_left hb (show 0 ≤ orbit12Base k α from (exp_pos _).le)
  have hs := T.sum (fun y => y^α) (zero_rpow h0)
  dsimp only at hs
  rw [Nat.cast_one,one_mul,hx,mul_rpow (inv_nonneg.mpr hk'.le) hz,←mul_assoc,
    ←orbit12_base k α hk] at hs
  linarith only [hs,ht,rpow_nonneg T.1.le α]

theorem orbit12_end_index (hk : 0 < k) (hh : log k < h)
    (hu : h < log (↑(k+1):ℝ)) :
    endSupport h = k+1 ∧ endUpper h = k := by
  have h₁ : k < endSupport h :=
    Nat.lt_ceil.mpr ((log_lt_iff_lt_exp (Nat.cast_pos.mpr hk)).mp hh)
  have h₂ : endSupport h ≤ k+1 :=
    Nat.ceil_le.mpr ((le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.succ_pos k))).mp hu.le)
  have he : endSupport h = k+1 := by omega
  exact ⟨he,by rw [endUpper,he,if_neg hu.ne,Nat.add_sub_cancel]⟩

variable [NeZero n]

theorem orbit12_small_mass (ha : 1 < α) (ho : Orbit11Opt false α h p)
    (hi : ∃ i, 0 < p i ∧ p i < orbit12Floor n (2 * rankU (α-1))) :
    smallEnd p := by
  by_contra h
  obtain ⟨_,_,_,_,hb⟩ := rank_min_law ha ho.1 ho.2.1 ho.2.2 h
  obtain ⟨i,hp,he⟩ := hi
  exact he.not_le ((orbit12_floor_le p _).trans (hb i hp))

theorem Orbit12Only.right (ho : Orbit12Only n α k) (ha : 1 < α) (hk : 0 < k)
    (hn : k ≤ n) (hM : 0 < M) :
    ∃ B > orbit11UniformWidth k, ∀ q : Fin n → ℝ,
      Orbit11Opt false α (entropy α q) q → log k < entropy α q →
      entropy α q < log (↑(k+1):ℝ) → gaussianWidth q < B →
      orbit11UniformWidth k + M*(orbit12Base k α - ∑ i, q i ^ α) < gaussianWidth q := by
  let L := M*α*orbit12Base k α
  let R := 2 * rankU (α-1)
  obtain ⟨B,hB,hb⟩ := ho.tiny ha hk hn
    (lt_min (orbit12_floor_pos n R) (orbit12_floor_pos n L))
  refine ⟨B,hB,?_⟩
  intro q hq hh hu hw
  have hs := entropy_le_log_support hq.1 ha
  have hc : k < (positiveSupport q).card := by
    by_contra! h
    exact hh.not_le (hs.trans (log_le_log (Nat.cast_pos.mpr (support_pos hq.1))
      (by exact_mod_cast h)))
  obtain ⟨i,hi,hi'⟩ := hb q hq.1 hh.le hc hw
  obtain ⟨hi1,hi2⟩ := lt_min_iff.mp hi'
  have hend := orbit12_small_mass ha hq ⟨i,hi,hi1⟩
  have ht := (smallEnd_iff ha hq.1 rfl).mp hend
  obtain ⟨hs',he⟩ := orbit12_end_index hk hh hu
  rw [hs',he,show k+1-k=1 by omega] at ht
  obtain ⟨x,z,T⟩ := ht
  have hz : z < orbit12Floor n L := by
    rcases T.2.2.2.2 i with e|e|e
    · exact T.2.1.trans (e.symm.trans_lt hi2)
    · exact e.symm.trans_lt hi2
    exact (hi.ne' e).elim
  obtain ⟨c,hc'⟩ := min_solution ha hq.1 hq.2.1 hq.2.2
  refine lt_of_le_of_lt ?_ (hc'.gap12 T hk hz ha)
  apply add_le_add (le_refl _)
  refine (mul_le_mul_of_nonneg_left (T.deficit12 hq.1 ha hk) hM.le).trans_eq ?_
  unfold L
  ring

end Selection
