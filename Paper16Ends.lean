import Fill15Final
import List12Endpoint

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {α h : ℝ}

/-- Each block is followed by the specified number of lower entries,
then by zeros. The empty lower block includes the uniform endpoint. -/
def paper16Block (p : Fin n → ℝ) (k l : ℕ) :=
  ∃ x y : ℝ, 0 < y ∧ y < x ∧ (k:ℝ)*x+(l:ℝ)*y = 1 ∧ p = rankedMass n k l x y

theorem paper16_block {k l : ℕ} (hp : Law p) (hs : Antitone p)
    (ht : TwoPattern p k l) : paper16Block p k l := by
  obtain ⟨x,y,hxy⟩ := ht
  exact ⟨x,y,hxy.1,hxy.2.1,hxy.total.mp hp,hxy.ranked hs⟩

/-- Family uniqueness is at the given entropy and within the indicated
sorted family. Ties between different families are allowed. -/
def Paper16Ends (α h : ℝ) (p : Fin n → ℝ) :=
  let r := (positiveSupport p).card
  (List12P α h p ∧ (∀ q : Fin n → ℝ, List12P α h q → q = p) ∧
    r = endSupport h ∧ paper16Block p (endUpper h) (endSupport h-endUpper h)) ∨
  (2 < r ∧ r ≤ n ∧ 0 < h ∧ h < log r ∧ List12Q r α h p ∧
    (∀ q : Fin n → ℝ, List12Q r α h q → q = p) ∧ paper16Block p 1 (r-1))

theorem paper16_local [NeZero n] (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hs : Antitone p) (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    Paper16Ends α h p := by
  rcases list12_local ha hp he hs hm (gaussian15_local ha hp he hm) with
    ⟨hP,hu⟩|⟨hr,hn,h0,h1,hQ,hu⟩
  · have ht := (smallEnd_iff ha hp he).mp hP.2.2.1
    refine Or.inl ⟨hP,hu,?_,paper16_block hp hs ht⟩
    rw [ht.support_card,Nat.add_sub_of_le]
    unfold endUpper
    split <;> omega
  exact Or.inr ⟨hr,hn,h0,h1,hQ,hu,paper16_block hp hs hQ.2⟩

/-- Theorem 71 without either of the original restrictions. -/
theorem paper16_global [NeZero n] (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hs : Antitone p) (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    Paper16Ends α h p := by
  apply paper16_local ha hp he hs
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

/-- Absolute thresholds in the original quantifier order. -/
theorem theorem71_uniform :
    ∃ r₀ : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (n : ℕ) [NeZero n] (β h : ℝ) (p : Fin n → ℝ), 0 < β → Antitone p →
        Law p → entropy (1+β) p = h →
        IsMinOn gaussianWidth {q | Law q ∧ entropy (1+β) q = h} p →
        (r₀ < (positiveSupport p).card → Paper16Ends (1+β) h p) ∧
        (β < ε₀ → Paper16Ends (1+β) h p) := by
  refine ⟨1,1,one_pos,?_⟩
  intro n _ β h p hb hs hp he hm
  have H := paper16_global (by linarith only [hb] : 1 < 1+β) hp he hs hm
  exact ⟨fun _ => H,fun _ => H⟩

end Selection