import Upper17Rank
import Orbit11Local

noncomputable section
open Set Real
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h u d : ℝ} {p : Fin n → ℝ}

theorem upper17_rule (ha : 1 < α) (hp : Orbit11Opt true α h p) :
    ∀ i j r, 0 < p i → p i < p j → p j < p r → ∃! s, p s = p j := by
  obtain ⟨hp,he,hm⟩ := hp
  simp only [if_true] at hm
  have hl : IsLocalMaxOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact ((theorem21 ha hp he).maximum hl).2

theorem upper17_single {i j r : Fin n} {s : Finset (Fin n)}
    (ha : 1 < α) (hp : Orbit11Opt true α h p)
    (hi : 0 < p i) (hj : p i < p j) (hr : p j < p r)
    (hs : ∀ q ∈ s, p q = p j) : s.card ≤ 1 := by
  obtain ⟨t,_,ht⟩ := upper17_rule ha hp i j r hi hj hr
  exact Finset.card_le_one.mpr fun a he b hf => (ht a (hs a he)).trans (ht b (hs b hf)).symm

/-- If a maximizing ray continues past a tie then the block which
crosses into the middle must be a singleton. -/
theorem upper17_cross (B : Orbit11Block n k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ha : 1 < α)
    (hd : 0 < d) (hp : Orbit11Opt true α h (B.ray u d)) :
    (u < 0 → k = 1) ∧ (1 < u → m = 1) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hk.trans_eq B.cardA.symm)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hl.trans_eq B.cardB.symm)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (hm.trans_eq B.cardC.symm)
  obtain ⟨hs,he⟩ := B.seed_ok hk
  have ht : StrictMono (orbit11J k l m u d) := by
    rw [←B.score he]
    exact gaussianJ_strictMono hs _
  have hpos (t : ℝ) : 0 < orbit11J k l m u d t := by
    rw [←B.score he]
    exact gaussianJ_pos hs _ _
  have hx : B.ray u d r < B.ray u d i := by
    rw [Orbit11Block.ray,B.vecC hr,B.vecA hi]
    exact ht (neg_lt_zero.mpr hd)
  constructor
  · intro hu
    have h₀ : 0 < B.ray u d r := by
      rw [Orbit11Block.ray,B.vecC hr]
      exact hpos _
    have h₁ : B.ray u d i < B.ray u d j := by
      rw [Orbit11Block.ray,B.vecA hi,B.vecB hj]
      exact ht (neg_pos.mpr (mul_neg_of_neg_of_pos hu hd))
    have hn : B.first.card ≤ 1 := upper17_single ha hp h₀ hx h₁
      (fun q hq => by rw [Orbit11Block.ray,B.vecA hq,B.vecA hi])
    exact Nat.le_antisymm (B.cardA.symm.trans_le hn) hk
  intro hu
  have h₀ : 0 < B.ray u d j := by
    rw [Orbit11Block.ray,B.vecB hj]
    exact hpos _
  have h₁ : B.ray u d j < B.ray u d r := by
    rw [Orbit11Block.ray,B.vecB hj,B.vecC hr]
    exact ht (neg_lt_neg (lt_mul_of_one_lt_left hd hu))
  have hn : B.third.card ≤ 1 := upper17_single ha hp h₀ h₁ hx
    (fun q hq => by rw [Orbit11Block.ray,B.vecC hq,B.vecC hr])
  exact Nat.le_antisymm (B.cardC.symm.trans_le hn) hm

end Selection