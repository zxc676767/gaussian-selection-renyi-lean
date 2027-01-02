import Run18OrderDropSize

/-! A bounded binary search with an explicit history. Thresholds beyond the last possible answer cost no test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℕ → Prop} [DecidablePred p] {L M J K : ℕ}

def orderbis18Run (p : ℕ → Prop) [DecidablePred p] (M : ℕ) : ℕ → ℕ → ℕ × List ℕ
  | 0, L => (L,[])
  | K+1,L =>
    let D := L + 2^K
    if D ≤ M then
      let t := orderbis18Run p M K (if p D then D else L)
      (t.1,D :: t.2)
    else orderbis18Run p M K L

theorem orderbis18_trace (p : ℕ → Prop) [DecidablePred p] (M K L : ℕ) :
    (orderbis18Run p M K L).2.length ≤ K ∧
    (orderbis18Run p M K L).2.Nodup ∧
    ∀ D ∈ (orderbis18Run p M K L).2, L < D ∧ D < L + 2^K ∧ D ≤ M := by
  induction K generalizing L with
  | zero => simp [orderbis18Run]
  | succ K ih =>
    rw [orderbis18Run,pow_succ]
    have h : 0 < (2:ℕ)^K := by positivity
    by_cases hd : L + 2^K ≤ M
    · simp only [if_pos hd,List.length_cons,List.nodup_cons,List.mem_cons]
      let R := if p (L + 2^K) then L + 2^K else L
      have hr : R = L + 2^K ∨ R = L := by unfold R; split <;> simp
      obtain ⟨ht,hn,hu⟩ := ih R
      refine ⟨Nat.succ_le_succ ht,⟨?_,hn⟩,?_⟩
      · intro he
        have := hu _ he
        omega
      rintro D (rfl|he)
      · omega
      have := hu D he
      omega
    simp only [if_neg hd]
    obtain ⟨ht,hn,hu⟩ := ih L
    refine ⟨Nat.le.step ht,hn,fun D he => ?_⟩
    have := hu D he
    omega

end Selection
