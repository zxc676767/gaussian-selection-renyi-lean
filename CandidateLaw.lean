import PowerProfile
import RenyiLaw

/-!
# Exact finite-dimensional realization of the two scalar branches

The free label i and a disjoint set s of equal coordinates may be located
anywhere in Fin n. All remaining labels have zero mass. Uniqueness is within
a specified branch with fixed labels, and makes no optimality assumption.
-/
noncomputable section
open Finset
namespace Selection

variable {n : ℕ} {s : Finset (Fin n)} {i : Fin n} {a α h : ℝ}

def candidateLaw (s : Finset (Fin n)) (i : Fin n) (a : ℝ) (j : Fin n) : ℝ :=
  if j = i then a else if j ∈ s then (1-a)/(s.card:ℝ) else 0

theorem candidateAt (s : Finset (Fin n)) (i : Fin n) (a : ℝ) :
    candidateLaw s i a i = a := by simp [candidateLaw]

theorem candidateTail (hi : i ∉ s) {j : Fin n} (hj : j ∈ s) (a : ℝ) :
    candidateLaw s i a j = (1-a)/(s.card:ℝ) := by
  have hne : j ≠ i := fun he => hi (he ▸ hj)
  simp [candidateLaw, hne, hj]

theorem candidateOff {j : Fin n} (hj : j ∉ insert i s) (a : ℝ) :
    candidateLaw s i a j = 0 := by
  simp only [mem_insert, not_or] at hj
  simp [candidateLaw, hj.1, hj.2]

theorem candidateSum (hi : i ∉ s) (a : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j, f (candidateLaw s i a j) = f a + (s.card:ℝ) * f ((1-a)/(s.card:ℝ)) := by
  rw [← sum_subset (subset_univ (insert i s))
    (fun j _ hj => by rw [candidateOff hj a, hf]), sum_insert hi, candidateAt]
  congr 1
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun j hj => congrArg f (candidateTail hi hj a))

theorem candidateIsLaw (hi : i ∉ s) (hs : 0 < s.card) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Law (candidateLaw s i a) := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs
  constructor
  · intro j
    unfold candidateLaw
    split
    · exact ha.1
    · split
      · exact div_nonneg (sub_nonneg.mpr ha.2) hn.le
      · exact le_rfl
  · have hsum := candidateSum hi a (fun x => x) rfl
    dsimp only at hsum
    rw [hsum, mul_div_cancel₀ _ hn.ne']
    ring

theorem candidatePower (hi : i ∉ s) (hα : 1 < α) (a : ℝ) :
    ∑ j, candidateLaw s i a j ^ α = powerProfile s.card α a :=
  candidateSum hi a (fun x => x ^ α) (Real.zero_rpow (show α ≠ 0 by linarith))

theorem candidateEntropy (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    entropy α (candidateLaw s i a) = h ↔ powerProfile s.card α a = Real.exp ((1-α)*h) := by
  rw [entropy_fiber_eq_power (candidateIsLaw hi hs ha) hα, candidatePower hi hα]

theorem candidateSupport (hi : i ∉ s) (hs : 0 < s.card) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    positiveSupport (candidateLaw s i a) = insert i s := by
  ext j
  rw [mem_positiveSupport]
  constructor
  · intro hj
    by_contra hn
    rw [candidateOff hn] at hj
    exact lt_irrefl _ hj
  · intro hj
    rcases mem_insert.mp hj with rfl | hjs
    · rw [candidateAt]
      exact ha.1
    · rw [candidateTail hi hjs]
      exact div_pos (sub_pos.mpr ha.2) (Nat.cast_pos.mpr hs)

theorem candidateCenterInside (hs : 0 < s.card) :
    1/((s.card:ℝ)+1) ∈ Set.Ioo (0:ℝ) 1 := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs
  have hn' : 0 < (s.card:ℝ)+1 := by linarith
  exact ⟨one_div_pos.mpr hn', (div_lt_iff₀ hn').mpr (by linarith)⟩

theorem leftCandidateUnique (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α)
    (hl : Real.log s.card ≤ h) (hu : h ≤ Real.log ((s.card:ℝ)+1)) :
    ∃! a : ℝ, a ∈ Set.Icc 0 (1/((s.card:ℝ)+1)) ∧ Law (candidateLaw s i a) ∧
      entropy α (candidateLaw s i a) = h := by
  obtain ⟨a,⟨ha,he⟩,hun⟩ := leftProfileUnique hs hα hl hu
  have h1 : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.1, ha.2.trans (candidateCenterInside hs).2.le⟩
  refine ⟨a, ⟨ha, candidateIsLaw hi hs h1, (candidateEntropy hi hs hα h1).mpr he⟩, ?_⟩
  rintro b ⟨hb,_,hb'⟩
  exact hun b ⟨hb, (candidateEntropy hi hs hα
    ⟨hb.1, hb.2.trans (candidateCenterInside hs).2.le⟩).mp hb'⟩

theorem rightCandidateUnique (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α)
    (hl : 0 ≤ h) (hu : h ≤ Real.log ((s.card:ℝ)+1)) :
    ∃! a : ℝ, a ∈ Set.Icc (1/((s.card:ℝ)+1)) 1 ∧ Law (candidateLaw s i a) ∧
      entropy α (candidateLaw s i a) = h := by
  obtain ⟨a,⟨ha,he⟩,hun⟩ := rightProfileUnique hs hα hl hu
  have h1 : a ∈ Set.Icc (0:ℝ) 1 := ⟨(candidateCenterInside hs).1.le.trans ha.1, ha.2⟩
  refine ⟨a, ⟨ha, candidateIsLaw hi hs h1, (candidateEntropy hi hs hα h1).mpr he⟩, ?_⟩
  rintro b ⟨hb,_,hb'⟩
  exact hun b ⟨hb, (candidateEntropy hi hs hα
    ⟨(candidateCenterInside hs).1.le.trans hb.1, hb.2⟩).mp hb'⟩

/-- The labels are fixed but the common remaining mass is unspecified. -/
def EqualRemainder (s : Finset (Fin n)) (i : Fin n) (p : Fin n → ℝ) : Prop :=
  (∃ b : ℝ, ∀ j ∈ s, p j = b) ∧ ∀ j ∉ insert i s, p j = 0

theorem candidateEqualRemainder (hi : i ∉ s) (a : ℝ) :
    EqualRemainder s i (candidateLaw s i a) :=
  ⟨⟨_, fun _ hj => candidateTail hi hj a⟩, fun _ hj => candidateOff hj a⟩

theorem equalRemainderEq (hi : i ∉ s) (hs : 0 < s.card) {p : Fin n → ℝ} (hp : Law p)
    (hr : EqualRemainder s i p) : p = candidateLaw s i (p i) := by
  obtain ⟨⟨b,hb⟩,hz⟩ := hr
  have hsum : p i + (s.card:ℝ)*b = 1 := by
    have hbe : ∑ j ∈ s, p j = ∑ _j ∈ s, b := sum_congr rfl hb
    have he := hp.2
    rw [← sum_subset (subset_univ (insert i s)) (fun j _ hj => hz j hj),
        sum_insert hi, hbe, sum_const, nsmul_eq_mul] at he
    exact he
  have hv : b = (1-p i)/(s.card:ℝ) := by
    apply (eq_div_iff (Nat.cast_pos.mpr hs : 0 < (s.card:ℝ)).ne').mpr
    linarith
  funext j
  by_cases hj : j ∈ insert i s
  · rcases mem_insert.mp hj with rfl | hjs
    · rw [candidateAt]
    · rw [candidateTail hi hjs, hb j hjs, hv]
  · rw [hz j hj, candidateOff hj]

def candidateFiber (s : Finset (Fin n)) (i : Fin n) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | Law p ∧ EqualRemainder s i p ∧ entropy α p = h}

theorem candidateFiberEq (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α) {p : Fin n → ℝ} :
    p ∈ candidateFiber s i α h ↔ p = candidateLaw s i (p i) ∧ p i ∈ Set.Icc (0:ℝ) 1 ∧
      powerProfile s.card α (p i) = Real.exp ((1-α)*h) := by
  constructor
  · rintro ⟨hp,hr,he⟩
    have heq := equalRemainderEq hi hs hp hr
    have h1 : p i ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1 i, law_le_one hp i⟩
    rw [heq] at he
    exact ⟨heq, h1, (candidateEntropy hi hs hα h1).mp he⟩
  · rintro ⟨heq,h1,he⟩
    rw [heq]
    exact ⟨candidateIsLaw hi hs h1, candidateEqualRemainder hi _,
      (candidateEntropy hi hs hα h1).mpr he⟩

/-- Where both branches exist they exhaust the fiber. They coalesce exactly
at the uniform endpoint, including when some other labels are padded by zero. -/
theorem candidateTwoBranches (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α)
    (hl : Real.log s.card ≤ h) (hu : h ≤ Real.log ((s.card:ℝ)+1)) :
    ∃ p q : Fin n → ℝ, candidateFiber s i α h = {p, q} ∧ p i ≤ q i ∧
      (p = q ↔ h = Real.log ((s.card:ℝ)+1)) := by
  have h0 : 0 ≤ h :=
    (Real.log_nonneg (Nat.one_le_cast.mpr hs)).trans hl
  obtain ⟨a,⟨ha,hpa,hea⟩,ua⟩ := leftCandidateUnique hi hs hα hl hu
  obtain ⟨b,⟨hb,hpb,heb⟩,ub⟩ := rightCandidateUnique hi hs hα h0 hu
  have hpa' := candidateEqualRemainder hi a
  have hpb' := candidateEqualRemainder hi b
  refine ⟨candidateLaw s i a, candidateLaw s i b, ?_, ?_, ?_⟩
  · ext p
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp,hr,he⟩
      have heq := equalRemainderEq hi hs hp hr
      have h1 := hp.1 i
      have h2 := law_le_one hp i
      rw [heq] at hp he ⊢
      rcases le_total (p i) (1/((s.card:ℝ)+1)) with hle | hge
      · exact Or.inl (congrArg (candidateLaw s i) (ua _ ⟨⟨h1,hle⟩,hp,he⟩))
      · exact Or.inr (congrArg (candidateLaw s i) (ub _ ⟨⟨hge,h2⟩,hp,he⟩))
    · rintro (rfl | rfl)
      · exact ⟨hpa,hpa',hea⟩
      · exact ⟨hpb,hpb',heb⟩
  · rw [candidateAt, candidateAt]
    exact ha.2.trans hb.1
  · have hc := Set.Ioo_subset_Icc_self (candidateCenterInside hs)
    have ec := (candidateEntropy hi hs hα hc).mpr (profileAtCenter hs α)
    constructor
    · intro he
      have he' := congrFun he i
      rw [candidateAt, candidateAt] at he'
      have hac := le_antisymm ha.2 (hb.1.trans_eq he'.symm)
      rw [hac] at hea
      exact hea.symm.trans ec
    · intro he
      have hpc := candidateIsLaw hi hs hc
      have ha' := ua _ ⟨⟨hc.1,le_rfl⟩,hpc,ec.trans he.symm⟩
      have hb' := ub _ ⟨⟨le_rfl,hc.2⟩,hpc,ec.trans he.symm⟩
      exact congrArg (candidateLaw s i) (ha'.symm.trans hb')

theorem candidateFiberNonempty (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α) :
    (candidateFiber s i α h).Nonempty ↔ h ∈ Set.Icc 0 (Real.log ((s.card:ℝ)+1)) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨_,hx,he⟩ := (candidateFiberEq hi hs hα).mp hp
    rcases le_total (p i) (1/((s.card:ℝ)+1)) with hle | hge
    · have hh := (leftProfileRange hs hα).mp ⟨_,⟨hx.1,hle⟩,he⟩
      exact ⟨(Real.log_nonneg (Nat.one_le_cast.mpr hs)).trans hh.1, hh.2⟩
    · exact (rightProfileRange hs hα).mp ⟨_,⟨hge,hx.2⟩,he⟩
  · intro hh
    obtain ⟨a,⟨_,hp,he⟩,_⟩ := rightCandidateUnique hi hs hα hh.1 hh.2
    exact ⟨_,hp,candidateEqualRemainder hi a,he⟩

theorem candidateOneBranch (hi : i ∉ s) (hs : 0 < s.card) (hα : 1 < α)
    (hl : 0 ≤ h) (hu : h < Real.log s.card) :
    ∃ q : Fin n → ℝ, candidateFiber s i α h = {q} ∧ 1/((s.card:ℝ)+1) < q i := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs
  have hub := hu.trans (Real.log_lt_log hn (show (s.card:ℝ) < (s.card:ℝ)+1 by linarith))
  obtain ⟨b,⟨hb,hpb,heb⟩,ub⟩ := rightCandidateUnique hi hs hα hl hub.le
  have hq : candidateLaw s i b ∈ candidateFiber s i α h :=
    ⟨hpb,candidateEqualRemainder hi b,heb⟩
  have hbig : ∀ p ∈ candidateFiber s i α h, 1/((s.card:ℝ)+1) < p i := by
    intro p hp
    obtain ⟨_,hx,he⟩ := (candidateFiberEq hi hs hα).mp hp
    exact lt_of_not_ge (fun hn' =>
      (not_le.mpr hu) ((leftProfileRange hs hα).mp ⟨_,⟨hx.1,hn'⟩,he⟩).1)
  refine ⟨_, ?_, hbig _ hq⟩
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    have hge := (hbig p h).le
    obtain ⟨hp,hr,he⟩ := h
    have heq := equalRemainderEq hi hs hp hr
    have h2 := law_le_one hp i
    rw [heq] at hp he ⊢
    exact congrArg (candidateLaw s i) (ub _ ⟨⟨hge,h2⟩,hp,he⟩)
  · rintro rfl
    exact hq

theorem candidateSupportAtZero (hi : i ∉ s) (hs : 0 < s.card) :
    positiveSupport (candidateLaw s i 0) = s := by
  ext j
  rw [mem_positiveSupport]
  constructor
  · intro hj
    by_contra hn
    by_cases he : j = i
    · rw [he, candidateAt] at hj
      exact lt_irrefl _ hj
    · have hn' : j ∉ insert i s := by simp [he, hn]
      rw [candidateOff hn'] at hj
      exact lt_irrefl _ hj
  · intro hj
    rw [candidateTail hi hj, sub_zero]
    exact one_div_pos.mpr (Nat.cast_pos.mpr hs)

theorem candidateSupportAtOne (s : Finset (Fin n)) (i : Fin n) :
    positiveSupport (candidateLaw s i 1) = {i} := by
  ext j
  by_cases he : j = i <;> simp [mem_positiveSupport, candidateLaw, he]

theorem candidateOrder (hi : i ∉ s) (hs : 0 < s.card) {j : Fin n} (hj : j ∈ s) (a : ℝ) :
    (candidateLaw s i a i < candidateLaw s i a j ↔ a < 1/((s.card:ℝ)+1)) ∧
    (candidateLaw s i a j < candidateLaw s i a i ↔ 1/((s.card:ℝ)+1) < a) := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs
  have hn' : 0 < (s.card:ℝ)+1 := by linarith
  rw [candidateAt, candidateTail hi hj, lt_div_iff₀ hn, lt_div_iff₀ hn',
    div_lt_iff₀ hn, div_lt_iff₀ hn']
  constructor <;> constructor <;> intro h <;> linarith

end Selection

