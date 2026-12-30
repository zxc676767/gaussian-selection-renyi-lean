import Low8Contact
import Rank8Split

noncomputable section
open Real Set Finset
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q x y β : ℝ} {i j k : Fin n}

theorem PriceSolution.low8_span (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (l : Fin n) (hl : 0 < u l) :
    (α-1)*gaussianM u c 0 * (-c l) ≤ 1 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have htop : c i = 0 := by
    obtain ⟨a,hp,hz⟩ := hs.top
    have hle : u a ≤ u i := by
      by_cases h : a = i
      · exact (congrArg u h).le
      by_cases h' : a = j
      · rw [h']; exact (hjk.trans hki).le
      exact (hm a hp h h').trans_le hki.le
    exact le_antisymm (hf.price i hi).1 (hz.symm.trans_le (hs.rank_le ha hp hle))
  let p := log (u i/u k)
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have hb := hs.low8_top ha hr hf hj hjk hki htop h1
  have he : (u i)^(α-1) = (u k)^(α-1)*exp ((α-1)*p) := by
    rw [h1,endpoint_power hk]
  have hl0 : -c l ≤ T*(u i)^(α-1) := by
    rw [(hf.price l hl).2.2]
    linarith only [htop,(hf.price i hi).2.2,mul_pos hf.mult (rpow_pos_of_pos hl (α-1))]
  rw [he] at hl0
  linarith only [hb,mul_le_mul_of_nonneg_left hl0
    (mul_pos (sub_pos.mpr ha) (gaussianM_pos hs.law c 0)).le]

theorem low8_escape {m a s : ℝ} (hm : 0 < m) (hb : 0 < β) (hb0 : β ≤ 1/10^48)
    (hu : 0.000000000001 ≤ β*m^2) (hh : β*m*a ≤ 1) (hs : s ≤ a) :
    10^18 ≤ m ∧ s ≤ 10^15*m := by
  constructor
  · by_contra! h
    have h1 := pow_lt_pow_left₀ h hm.le (by decide : (2:ℕ) ≠ 0)
    linarith only [hu,mul_le_mul_of_nonneg_right hb0 (sq_nonneg m),h1]
  apply hs.trans
  apply le_of_mul_le_mul_left _ (mul_pos hb hm)
  linarith only [hu,hh]

end Selection
