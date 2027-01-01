import Run18BarrierPair
import Run18BarrierMass
import Run18BarrierProfile

/-! A finite-dimensional obstruction at entropy log 2. The competing
two-point law need not itself be optimal. -/
noncomputable section
open Real Set
namespace Selection

def Barrier18Race (n : ℕ) [NeZero n] (a : ℝ) : Prop :=
  ∃ p : Fin n → ℝ, Law p ∧ entropy a p = log 2 ∧ TwoPattern p 1 (n-1) ∧
    IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = log 2} p

def barrier18Error (k z : ℝ) := clip10U z + barrier18C/(1+k^2)

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem barrier18_witness (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a) (z : ℝ) :
    ∃ b, TwoRoot 1 (n-1) a (log 2) b ∧
      bin18Lambda * log 2 - barrier18Error (barrier18K (n-1)) z ≤
        (1-b)*(barrier18K (n-1)+z) := by
  obtain ⟨p,hp,he,⟨x,y,ht⟩,hw⟩ := hr
  obtain ⟨b,hb,hx,_⟩ := ht.root (by decide) (by omega) ha hp he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (massClass p x).card by rw [ht.2.2.1];decide)
  have hpi := mem_massClass.mp hi
  simp only [Nat.cast_one,div_one] at hx
  obtain ⟨q,hq,hqe,hqw⟩ := barrier18_pair (n := n) (by omega) ha
  have hc := (isMaxOn_iff.mp hw q (show q ∈ {v | Law v ∧ entropy a v = log 2}
    from ⟨hq,hqe⟩)).trans (barrier18_upper (by omega) hp i z)
  rw [hqw,hpi,hx] at hc
  refine ⟨b,hb,?_⟩
  unfold barrier18Error
  linarith only [hc]

theorem barrier18_test (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a)
    (z : ℝ) (hz : 0 ≤ z) :
    (bin18Lambda * log 2 - barrier18Error (barrier18K (n-1)) z) *
      (1-exp (-((a-1)*log (↑(n-1 : ℕ) : ℝ)))) ≤
        (a-1)*log 2*(barrier18K (n-1)+z) := by
  obtain ⟨b,hb,hd⟩ := barrier18_witness hn ha hr z
  have hm : 1 < n-1 := by omega
  have hm' := log_pos (show (1:ℝ) < ↑(n-1 : ℕ) by exact_mod_cast hm)
  have ht' := mul_pos (sub_pos.mpr ha) hm'
  have hp' := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le))
  obtain ⟨hs,hr'⟩ := barrier18_mass (show 0 < n-1 by omega) ha hb
  refine (mul_le_mul_of_nonneg_right hd hp').trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hs.trans hr') (add_nonneg (sqrt_nonneg _) hz)

end Selection
