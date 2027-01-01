import D16Kernel
import D16Cut
import D16Fail

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u v : Fin n → ℝ} {i j k : Fin n} {α h t T η : ℝ}

theorem PriceSolution.d16_at (hs : PriceSolution α h u v) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) (h0 : v i = 0) :
    d16Kernel (-v k) (v k-v j) t = d16At u v i j k t := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have hk := hj.trans hjk
  have hJ := triad11_integral hn (hk.trans hki) hk hj h0 (hs.ordered ha hk hki)
    (hs.ordered ha hj hjk)
  have hp := hs.min12_labels hn hj hjk hki
  dsimp only at hp
  rw [h0,zero_sub] at hp
  dsimp only [d16At,d16Kernel]
  rw [hp.1,hp.2.1,hp.2.2.1,h0,zero_sub,neg_neg,show -(-v k+(v k-v j)) = v j by ring,hJ]

theorem PriceSolution.d16_criterion (hs : PriceSolution α h u v) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) (h0 : v i = 0)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, v l = η + T * (u l)^(α-1)) :
    diagonalTest α T u v (blockStep u i j 1 ((v k-v j)/(v i-v k))) ↔
      d16Kernel (-v k) (v k-v j) (α-1) ≤ 0 := by
  rw [hs.d16_at ha hj hjk hki hn h0]
  exact hs.d16_iff ha hj hjk hki hn hT hc

/-- A failing endpoint is a necessary, not sufficient, condition for a
counterexample. This implication already covers the whole quadrant. -/
theorem PriceSolution.d16_bad_endpoint (hs : PriceSolution α h u v) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, v l = η + T * (u l)^(α-1))
    (hw : diagonalTest α T u v (blockStep u i j 1 ((v k-v j)/(v i-v k))))
    {r s : ℝ} (hr : 0 < r) (hs' : s ≤ 1) (ht : α-1 ∈ Icc r s) :
    d16Kernel (-v k) (v k-v j) r ≤ 0 ∨ d16Kernel (-v k) (v k-v j) s ≤ 0 := by
  have h0 := (hs.d16_raw_cut ha hj hjk hki hn hT hc hw).1
  have hz := (hs.d16_criterion ha hj hjk hki hn h0 hT hc).mp hw
  have hx := sub_pos.mpr (hs.ordered ha (hj.trans hjk) hki)
  rw [h0,zero_sub] at hx
  have hy := sub_pos.mpr (hs.ordered ha hj hjk)
  by_contra! h
  exact (not_lt.mpr hz) (d16_kernel_interval hx hy hr hs' ht h.1 h.2)

end Selection