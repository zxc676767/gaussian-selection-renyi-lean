import Run18TerminalFinite
import Run18RelayInduction

/-! The signs in the induction are precisely those of the comparison
against a uniform law. Dimensions here are n+1, and b is the increment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} {a b c : ℝ}

theorem terminal18_good (ha : 0 < a) (hn : 3 ≤ n) :
    Terminal18Good n a ↔ ∀ s,
      Jump18Reversal s (n+1) (1+a) ↔ Orbit12Rel s (relay18End n) (1+a) := by
  letI : NeZero n := ⟨by omega⟩
  have h : 1 < 1+a := by linarith only [ha]
  rw [Terminal18Good,terminal18_nonneg h hn,(terminal18_signs h hn).2.2]
  exact ⟨fun ⟨hu,hv⟩ s => by cases s;exact hu;exact hv,fun hf => ⟨hf false,hf true⟩⟩

theorem terminal18_step [NeZero n] (hn : 3 ≤ n) (ho : Relay18Rule n b c)
    (hb : b ∈ Ioo 1 c) (ht : relay18End n < b) :
    (∀ a ∈ Ioo 0 (c-1), Terminal18Good n a) ↔ Relay18Test n b := by
  rw [← ho.iff_test (by omega) hb ht]
  constructor
  · intro h α hα s
    have ha : α-1 ∈ Ioo (0:ℝ) (c-1) := ⟨sub_pos.mpr hα.1,by linarith only [hα.2]⟩
    have hh := (terminal18_good ha.1 hn).mp (h _ ha) s
    rwa [show 1+(α-1) = α by ring] at hh
  intro h a ha
  exact (terminal18_good ha.1 hn).mpr
    (h _ ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)

theorem terminal18_run [NeZero m] {B : ℕ → ℝ} (hm : 3 ≤ m) (hd : m ≤ n)
    (hbase : Relay18Rule m (B m) c)
    (he : ∀ i ∈ Icc m n, B (i+1) = relay18End i)
    (ht : ∀ i ∈ Icc m n, Relay18Test i (B i)) (ha : a ∈ Ioo 0 (c-1)) :
    Terminal18Good n a := by
  have h₁ : m ≤ n+1 := hd.trans (Nat.le_succ _)
  have h₂ (i : ℕ) (hi : i ∈ Ico m (n+1)) : i ∈ Icc m n :=
    ⟨hi.1,Nat.le_of_lt_succ hi.2⟩
  have h := relay18_induct (by omega) h₁ hbase (fun i hi => he i (h₂ i hi))
    (fun i hi => ht i (h₂ i hi))
  rw [he n ⟨hd,le_rfl⟩] at h
  exact (terminal18_good ha.1 (hm.trans hd)).mpr
    (h (1+a) ⟨by linarith only [ha.1],by linarith only [ha.2]⟩).1

end Selection
