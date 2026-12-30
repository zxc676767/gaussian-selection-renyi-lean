import CandidateLaw

/-!
# The full Rényi fiber for a binary alphabet

Ordering the larger mass first removes the sole nontrivial symmetry.
The sorted law is unique at each feasible level, including entropy zero.
Consequently the entire fiber is simultaneously minimizing and maximizing
for every objective invariant under relabeling of probability laws.
-/

namespace Selection

theorem law_permute {n : ℕ} {p : Fin n → ℝ} (hp : Law p) (σ : Equiv.Perm (Fin n)) :
    Law (p ∘ σ) :=
  ⟨fun i => hp.1 (σ i), (Equiv.sum_comp σ p).trans hp.2⟩

theorem entropy_permute {n : ℕ} (α : ℝ) (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    entropy α (p ∘ σ) = entropy α p := by
  unfold entropy
  rw [show ∑ i, (p ∘ σ) i ^ α = ∑ i, p i ^ α from Equiv.sum_comp σ (fun i => p i ^ α)]

variable {α h : ℝ} {p q : Fin 2 → ℝ}

/-- On two labels, the equal-tail condition is automatic. -/
theorem binaryEqualRemainder (p : Fin 2 → ℝ) : EqualRemainder {1} 0 p := by
  constructor
  · exact ⟨p 1, fun j hj => congrArg p (Finset.mem_singleton.mp hj)⟩
  · exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

theorem binaryCandidate (hp : Law p) : p = candidateLaw {1} 0 (p 0) :=
  equalRemainderEq (by decide) (by decide) hp (binaryEqualRemainder p)

theorem binarySortedMass (hp : Law p) :
    p 1 ≤ p 0 ↔ 1/((({1} : Finset (Fin 2)).card:ℝ)+1) ≤ p 0 := by
  have ho := (candidateOrder (s := {1}) (i := (0 : Fin 2)) (j := 1)
    (by decide) (by decide) (by decide) (p 0)).1
  rw [← binaryCandidate hp] at ho
  simpa only [not_lt] using not_congr ho

theorem binarySortedInjective (hα : 1 < α) (hp : Law p) (hq : Law q)
    (hsp : p 1 ≤ p 0) (hsq : q 1 ≤ q 0) (he : entropy α p = entropy α q) :
    p = q := by
  have heq (p : Fin 2 → ℝ) := candidateFiberEq (s := {1}) (i := (0 : Fin 2)) (by decide)
    (by decide) (p := p) (h := entropy α q) hα
  obtain ⟨ep,_,hpw⟩ := (heq p).mp ⟨hp,binaryEqualRemainder p,he⟩
  obtain ⟨eq,_,hqw⟩ := (heq q).mp ⟨hq,binaryEqualRemainder q,rfl⟩
  have h0 := (rightProfileStrict (k := ({1} : Finset (Fin 2)).card) (by decide) hα).injOn
    ⟨(binarySortedMass hp).mp hsp, law_le_one hp 0⟩
    ⟨(binarySortedMass hq).mp hsq, law_le_one hq 0⟩ (hpw.trans hqw.symm)
  exact ep.trans ((congrArg (candidateLaw {1} 0) h0).trans eq.symm)

theorem binarySortedExistsUnique (hα : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log 2)) :
    ∃! p : Fin 2 → ℝ, Law p ∧ entropy α p = h ∧ p 1 ≤ p 0 := by
  have hh' : h ∈ Set.Icc 0 (Real.log ((2 : ℕ) : ℝ)) := by simpa using hh
  obtain ⟨p,hp,he⟩ := (entropy_attainable_iff (n := 2) (by decide) hα h).mpr hh'
  rcases le_total (p 1) (p 0) with hle | hge
  · refine ⟨p, ⟨hp,he,hle⟩, ?_⟩
    rintro q ⟨hq,heq,hsq⟩
    exact binarySortedInjective hα hq hp hsq hle (heq.trans he.symm)
  · let σ := Equiv.swap (0 : Fin 2) 1
    have hps := law_permute hp σ
    have hes := (entropy_permute α p σ).trans he
    have hss : (p ∘ σ) 1 ≤ (p ∘ σ) 0 := by simpa [σ] using hge
    refine ⟨p ∘ σ, ⟨hps,hes,hss⟩, ?_⟩
    rintro q ⟨hq,heq,hsq⟩
    exact binarySortedInjective hα hq hps hsq hss (heq.trans hes.symm)

/-- The law on the fiber is determined up to swapping its two labels. -/
theorem binaryEntropyIffSwap (hα : 1 < α) (hp : Law p) (hq : Law q) :
    entropy α p = entropy α q ↔ q = p ∨ q = p ∘ Equiv.swap 0 1 := by
  let σ := Equiv.swap (0 : Fin 2) 1
  have sorted (r : Fin 2 → ℝ) (hr : Law r) (hs : r 1 ≤ r 0)
      (he : entropy α r = entropy α q) : q = r ∨ q = r ∘ σ := by
    rcases le_total (q 1) (q 0) with hle | hge
    · exact Or.inl (binarySortedInjective hα hq hr hle hs he.symm)
    · have hss : (q ∘ σ) 1 ≤ (q ∘ σ) 0 := by simpa [σ] using hge
      have heq := binarySortedInjective hα (law_permute hq σ) hr hss hs
        ((entropy_permute α q σ).trans he.symm)
      right
      rw [← heq]
      funext i
      simp [σ, Equiv.swap_apply_self]
  constructor
  · intro he
    rcases le_total (p 1) (p 0) with hle | hge
    · exact sorted p hp hle he
    · have hss : (p ∘ σ) 1 ≤ (p ∘ σ) 0 := by simpa [σ] using hge
      rcases sorted _ (law_permute hp σ) hss ((entropy_permute α p σ).trans he) with h | h
      · exact Or.inr h
      · left
        rw [h]
        funext i
        simp [σ, Equiv.swap_apply_self]
  · rintro (rfl | rfl)
    · rfl
    · exact (entropy_permute α p _).symm

theorem binaryEntropyIffPerm (hα : 1 < α) (hp : Law p) (hq : Law q) :
    entropy α p = entropy α q ↔ ∃ σ : Equiv.Perm (Fin 2), q = p ∘ σ := by
  constructor
  · intro he
    rcases (binaryEntropyIffSwap hα hp hq).mp he with h | h
    · exact ⟨Equiv.refl _,h⟩
    · exact ⟨Equiv.swap 0 1,h⟩
  · rintro ⟨σ,rfl⟩
    exact (entropy_permute α p σ).symm

theorem binarySwapFixedIff (hα : 1 < α) (hp : Law p) :
    p = p ∘ Equiv.swap 0 1 ↔ entropy α p = Real.log 2 := by
  have he : entropy α p = Real.log 2 ↔ ∀ i, p i = (2 : ℝ)⁻¹ := by
    simpa using entropy_eq_log_iff hp hα
  rw [he]
  constructor
  · intro hs
    have h01 : p 0 = p 1 := by simpa using congrFun hs 0
    have hsum := hp.2
    rw [Fin.sum_univ_two] at hsum
    rw [Fin.forall_fin_two]
    constructor <;> linarith
  · intro hu
    funext i
    exact (hu i).trans (hu _).symm

/-- A canonical representative, its entire fiber, and the only coalescence level. -/
theorem binaryFiberExact (hα : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log 2)) :
    ∃ p : Fin 2 → ℝ, Law p ∧ entropy α p = h ∧ p 1 ≤ p 0 ∧
      {q : Fin 2 → ℝ | Law q ∧ entropy α q = h} = {p, p ∘ Equiv.swap 0 1} ∧
      (p = p ∘ Equiv.swap 0 1 ↔ h = Real.log 2) := by
  obtain ⟨p,⟨hp,he,hs⟩,_⟩ := binarySortedExistsUnique hα hh
  refine ⟨p,hp,he,hs,?_,by rw [binarySwapFixedIff hα hp, he]⟩
  ext q
  rw [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq,heq⟩
    exact (binaryEntropyIffSwap hα hp hq).mp (he.trans heq.symm)
  · rintro (rfl | rfl)
    · exact ⟨hp,he⟩
    · exact ⟨law_permute hp _, (entropy_permute α p _).trans he⟩

variable {F : (Fin 2 → ℝ) → ℝ}

theorem binaryInvariantConstant (hα : 1 < α)
    (hF : ∀ p, Law p → ∀ σ : Equiv.Perm (Fin 2), F (p ∘ σ) = F p)
    (hp : Law p) (hq : Law q) (he : entropy α p = entropy α q) : F p = F q := by
  obtain ⟨σ,rfl⟩ := (binaryEntropyIffPerm hα hp hq).mp he
  exact (hF p hp σ).symm

/-- Every feasible binary law is an extremizer in both directions. -/
theorem binaryFiberExtrema (hα : 1 < α)
    (hF : ∀ p, Law p → ∀ σ : Equiv.Perm (Fin 2), F (p ∘ σ) = F p)
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn F {q | Law q ∧ entropy α q = h} p ∧
    IsMaxOn F {q | Law q ∧ entropy α q = h} p := by
  rw [isMinOn_iff, isMaxOn_iff]
  exact ⟨fun _ hq => (binaryInvariantConstant hα hF hp hq.1 (he.trans hq.2.symm)).le,
    fun _ hq => (binaryInvariantConstant hα hF hp hq.1 (he.trans hq.2.symm)).ge⟩

theorem binaryExtremaExist (hα : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log 2))
    (hF : ∀ p, Law p → ∀ σ : Equiv.Perm (Fin 2), F (p ∘ σ) = F p) :
    ∃! p : Fin 2 → ℝ, Law p ∧ entropy α p = h ∧ p 1 ≤ p 0 ∧
      IsMinOn F {q | Law q ∧ entropy α q = h} p ∧
      IsMaxOn F {q | Law q ∧ entropy α q = h} p := by
  obtain ⟨p,⟨hp,he,hs⟩,hu⟩ := binarySortedExistsUnique hα hh
  refine ⟨p,⟨hp,he,hs,binaryFiberExtrema hα hF hp he⟩,?_⟩
  rintro q ⟨hq,heq,hsq,_⟩
  exact hu q ⟨hq,heq,hsq⟩

end Selection
