import SpotMonotone
import SpotSlope
import SpotRatio
import SpotDup

/-! A real-index form of the transition exponent theorem. -/
noncomputable section
open Set Real
namespace Selection
variable {θ a b k : ℝ}

theorem spotQ_range (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (hk : 1 < k) :
    θ < spotQ θ a k ∧ spotQ θ a k < 1 := by
  obtain ⟨hd,hanti,hb⟩ := spotLog_facts ht hu
  obtain ⟨hl,hr⟩ := spot_slope hd hanti hb (spot_log_order ha hk)
  rw [spotQ_slope ht ha hk,lt_div_iff₀ (ht.trans hl),div_lt_iff₀ (ht.trans hl),one_mul]
  exact ⟨mul_lt_of_lt_one_right ht hr,hl⟩

theorem spotQ_both (ht : 0 < θ) (hu : θ < 1) {l : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 1 < k) (hl : 1 < l) (h1 : (k-1)*a < (l-1)*b) (h2 : k*a < l*b) :
    spotQ θ a k < spotQ θ b l := by
  obtain ⟨hd,hanti,hh⟩ := spotLog_facts ht hu
  have hr := (spot_slope hd hanti hh (spot_log_order hb hl)).1
  rw [spotQ_slope ht ha hk,spotQ_slope ht hb hl]
  apply div_lt_div_of_pos_left ht (ht.trans hr)
  exact spot_slope_shift hd hanti (spot_log_order ha hk) (spot_log_order hb hl)
    (log_lt_log (mul_pos (sub_pos.mpr hk) ha) h1)
    (log_lt_log (mul_pos (by linarith : 0 < k) ha) h2)

theorem spotQ_increasing (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) :
    StrictMonoOn (spotQ θ a) (Ioi 1) := by
  intro k hk l hl hkl
  exact spotQ_both ht hu ha ha hk hl
    (mul_lt_mul_of_pos_right (sub_lt_sub_right hkl _) ha) (mul_lt_mul_of_pos_right hkl ha)

theorem spotQ_half (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (he : 2*a = 1-2*θ) :
    spotQ θ a 2 = 1/2 := by
  have h := spot_dup ht hu ha he
  have hp := log_pos (show (1:ℝ)<2 by norm_num)
  rw [spotQ,show (2:ℝ)-1=1 by norm_num,div_one,one_mul,spotMass,spotMass,h]
  field_simp
  ring

theorem spotQ_second (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) (h : 1-2*θ ≤ 2*a) :
    1/2 ≤ spotQ θ a 2 ∧ (spotQ θ a 2 = 1/2 ↔ 2*a = 1-2*θ) := by
  rcases h.eq_or_lt with e|e
  · exact ⟨(spotQ_half ht hu ha e.symm).ge,iff_of_true (spotQ_half ht hu ha e.symm) e.symm⟩
  have hh : (1:ℝ)/2 < spotQ θ a 2 := by
    rcases le_or_gt (1/2:ℝ) θ with h'|h'
    · exact h'.trans_lt (spotQ_range ht hu ha (by norm_num)).1
    let b := 1/2-θ
    have hb : 0 < b := sub_pos.mpr h'
    rw [← spotQ_half ht hu hb (show 2*b = 1-2*θ by unfold b;ring)]
    apply spotQ_both ht hu hb ha (by norm_num) (by norm_num) <;> unfold b <;> linarith
  exact ⟨hh.le,iff_of_false hh.ne' e.ne'⟩

theorem lemma4 (ht : 0 < θ) (hu : θ < 1) (ha : 0 < a) :
    StrictMonoOn (fun n : ℕ => spotQ θ a n) (Ici 2) ∧
    (∀ n : ℕ, 2 ≤ n → θ < spotQ θ a n ∧ spotQ θ a n < 1) ∧
    (1-2*θ ≤ 2*a → 1/2 ≤ spotQ θ a 2 ∧ (spotQ θ a 2 = 1/2 ↔ 2*a = 1-2*θ)) := by
  have hh (n : ℕ) (hn : 2 ≤ n) : (1:ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  refine ⟨?_,fun n hn => spotQ_range ht hu ha (hh n hn),spotQ_second ht hu ha⟩
  intro n hn m hm hnm
  exact spotQ_increasing ht hu ha (mem_Ioi.mpr (hh n hn)) (mem_Ioi.mpr (hh m hm))
    (Nat.cast_lt.mpr hnm)

end Selection
