import Run18RelayStep

/-! Iteration over an arbitrary finite interval. The input b i is
the proposed critical *order* at dimension i. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {m N : ℕ} [NeZero m] [NeZero N] {b : ℕ → ℝ} {c : ℝ}

theorem relay18_induct (hm : 2 ≤ m) (hd : m ≤ N)
    (hbase : Relay18Rule m (b m) c)
    (he : ∀ n ∈ Ico m N, b (n+1) = relay18End n)
    (ht : ∀ n ∈ Ico m N, Relay18Test n (b n)) :
    Relay18Rule N (b N) c := by
  suffices H : ∀ t, m ≤ t → t ≤ N → ∀ hz : NeZero t, @Relay18Rule t hz (b t) c
    from H N hd le_rfl inferInstance
  intro t hmt
  induction t,hmt using Nat.le_induction with
  | base => exact fun _ _ => hbase
  | succ n hn ih =>
    intro hN hz
    letI : NeZero n := ⟨by omega⟩
    have hw : n ∈ Ico m N := ⟨hn,hN⟩
    rw [he n hw]
    exact (ih (by omega) inferInstance).step (by omega) (ht n hw)

theorem relay18_interval (hm : 2 ≤ m) (hd : m ≤ N)
    (hbase : Relay18Rule m (b m) c)
    (he : ∀ n ∈ Ico m N, b (n+1) = relay18End n)
    (ht : ∀ n ∈ Ico m N, Relay18Test n (b n))
    (a : ℝ) (ha : a ∈ Ioo 1 c) :
    (Jump18Reversal false N a ↔ b N ≤ a) ∧
    (Jump18Reversal true N a ↔ b N < a) ∧
    (b N < a → ∃ k, Relay18Mark N a k) := by
  have h := relay18_induct hm hd hbase he ht a ha
  exact ⟨h.1 false,h.1 true,h.2⟩

end Selection
