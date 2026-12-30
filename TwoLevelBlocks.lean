import RenyiLaw

/-! Finite laws with two positive values. The multiplicities k,l refer to
the larger and smaller positive values respectively. Labels not in either
block have mass zero. We do not assume the probability coordinates ordered. -/
noncomputable section
open Finset
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {x y : ℝ}

def massClass (p : Fin n → ℝ) (x : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => p i = x)

theorem mem_massClass {i : Fin n} : i ∈ massClass p x ↔ p i = x := by
  simp [massClass]

def TwoMass (p : Fin n → ℝ) (k l : ℕ) (x y : ℝ) : Prop :=
  0 < y ∧ y < x ∧ (massClass p x).card = k ∧ (massClass p y).card = l ∧
    ∀ i, p i = x ∨ p i = y ∨ p i = 0

def TwoPattern (p : Fin n → ℝ) (k l : ℕ) : Prop :=
  ∃ x y : ℝ, TwoMass p k l x y

theorem TwoMass.px (ht : TwoMass p k l x y) : 0 < x := ht.1.trans ht.2.1

theorem TwoMass.nonneg (ht : TwoMass p k l x y) (i : Fin n) : 0 ≤ p i := by
  rcases ht.2.2.2.2 i with h | h | h
  · exact ht.px.le.trans_eq h.symm
  · exact ht.1.le.trans_eq h.symm
  · exact h.ge

theorem TwoMass.disjoint (ht : TwoMass p k l x y) :
    Disjoint (massClass p x) (massClass p y) := by
  rw [Finset.disjoint_left]
  intro i hx hy
  exact ht.2.1.ne ((mem_massClass.mp hy).symm.trans (mem_massClass.mp hx))

theorem TwoMass.support (ht : TwoMass p k l x y) :
    positiveSupport p = massClass p x ∪ massClass p y := by
  ext i
  rw [mem_positiveSupport, mem_union, mem_massClass, mem_massClass]
  constructor
  · intro h
    exact (ht.2.2.2.2 i).imp_right fun e => e.resolve_right h.ne'
  · rintro (e | e)
    · exact ht.px.trans_eq e.symm
    · exact ht.1.trans_eq e.symm

theorem TwoMass.support_card (ht : TwoMass p k l x y) :
    (positiveSupport p).card = k+l := by
  rw [ht.support, card_union_of_disjoint ht.disjoint, ht.2.2.1, ht.2.2.2.1]

theorem TwoPattern.support_card (ht : TwoPattern p k l) :
    (positiveSupport p).card = k+l := by
  obtain ⟨_,_,h⟩ := ht
  exact h.support_card

theorem TwoMass.zero_class (ht : TwoMass p k l x y) :
    massClass p 0 = (positiveSupport p)ᶜ := by
  ext i
  rw [mem_massClass, mem_compl, mem_positiveSupport, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (ht.nonneg i)⟩

theorem TwoMass.class_card (ht : TwoMass p k l x y) (z : ℝ) :
    (massClass p z).card =
      if z = x then k else if z = y then l else if z = 0 then n - (k+l) else 0 := by
  split
  · subst z
    exact ht.2.2.1
  next hx =>
    split
    · subst z
      exact ht.2.2.2.1
    next hy =>
      split
      · subst z
        rw [ht.zero_class, card_compl, Fintype.card_fin, ht.support_card]
      next hz =>
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_not_mem.mpr
        intro i hi
        have he := ht.2.2.2.2 i
        rw [mem_massClass.mp hi] at he
        exact he.elim hx fun h => h.elim hy hz

theorem TwoMass.permutation (hp : TwoMass p k l x y) (hq : TwoMass q k l x y) :
    ∃ σ : Equiv.Perm (Fin n), q = p ∘ σ := by
  let e (z : ℝ) : {i // q i = z} ≃ {i // p i = z} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hq.class_card z).trans (hp.class_card z).symm)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem massClass_perm (p : Fin n → ℝ) (x : ℝ) (σ : Equiv.Perm (Fin n)) :
    (massClass (p ∘ σ) x).card = (massClass p x).card := by
  have he : massClass (p ∘ σ) x = (massClass p x).image σ.symm := by
    ext i
    simp only [mem_massClass, Function.comp_apply, mem_image]
    constructor
    · intro hi
      exact ⟨σ i, hi, σ.symm_apply_apply i⟩
    · rintro ⟨j,hj,rfl⟩
      simpa using hj
  rw [he, card_image_of_injective _ σ.symm.injective]

theorem TwoMass.perm (ht : TwoMass p k l x y) (σ : Equiv.Perm (Fin n)) :
    TwoMass (p ∘ σ) k l x y :=
  ⟨ht.1, ht.2.1, (massClass_perm p x σ).trans ht.2.2.1,
    (massClass_perm p y σ).trans ht.2.2.2.1, fun i => ht.2.2.2.2 (σ i)⟩

theorem TwoMass.sum (ht : TwoMass p k l x y) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (p i) = (k:ℝ)*f x + (l:ℝ)*f y := by
  have hzero : ∀ i ∈ (univ : Finset (Fin n)), i ∉ positiveSupport p → f (p i) = 0 := by
    intro i _ hi
    have he := mem_massClass.mp (show i ∈ massClass p 0 by
      rw [ht.zero_class, mem_compl]
      exact hi)
    rw [he, hf]
  have he (z : ℝ) : ∑ i ∈ massClass p z, f (p i) = ∑ _i ∈ massClass p z, f z :=
    sum_congr rfl fun i hi => congrArg f (mem_massClass.mp hi)
  rw [← sum_subset (subset_univ (positiveSupport p)) hzero, ht.support,
    sum_union ht.disjoint, he x, he y, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ht.2.2.1, ht.2.2.2.1]

theorem TwoMass.total (ht : TwoMass p k l x y) :
    Law p ↔ (k:ℝ)*x + (l:ℝ)*y = 1 := by
  have he := ht.sum id rfl
  dsimp only [id] at he
  exact ⟨fun hp => he.symm.trans hp.2, fun hv => ⟨ht.nonneg, he.trans hv⟩⟩


/-- The first r labels in the ambient type, including r = n. -/
def initialLabels (n r : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => i.val < r)

theorem mem_initialLabels {r : ℕ} {i : Fin n} :
    i ∈ initialLabels n r ↔ i.val < r := by simp [initialLabels]

theorem card_initialLabels {r : ℕ} (hr : r ≤ n) : (initialLabels n r).card = r := by
  refine Eq.trans ?_ (card_range r)
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_range.mpr (mem_initialLabels.mp hi)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨⟨j,hj'.trans_le hr⟩, mem_initialLabels.mpr hj', rfl⟩

theorem mem_initial_of_lower {s : Finset (Fin n)}
    (hl : ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s) (i : Fin n) :
    i ∈ s ↔ i.val < s.card := by
  constructor
  · intro hi
    have h : initialLabels n (i.val + 1) ⊆ s := by
      intro j hj
      exact hl i hi j (Nat.le_of_lt_succ (mem_initialLabels.mp hj))
    have he := card_le_card h
    rw [card_initialLabels i.isLt] at he
    exact he
  · intro hi
    by_contra hn
    have h : s ⊆ initialLabels n i.val := by
      intro j hj
      rw [mem_initialLabels]
      by_contra! hge
      exact hn (hl j hj i hge)
    have he := card_le_card h
    rw [card_initialLabels i.isLt.le] at he
    exact (not_le.mpr hi) he

def rankedMass (n k l : ℕ) (x y : ℝ) (i : Fin n) : ℝ :=
  if i.val < k then x else if i.val < k+l then y else 0

theorem TwoMass.ranked (ht : TwoMass p k l x y) (hs : Antitone p) :
    p = rankedMass n k l x y := by
  have hx : ∀ i ∈ massClass p x, ∀ j, j ≤ i → j ∈ massClass p x := by
    intro i hi j hj
    have hle := hs hj
    rw [mem_massClass.mp hi] at hle
    apply mem_massClass.mpr
    rcases ht.2.2.2.2 j with he | he | he
    · exact he
    · exact (not_le.mpr ht.2.1 (hle.trans_eq he)).elim
    · exact (not_le.mpr ht.px (hle.trans_eq he)).elim
  have hu : ∀ i ∈ positiveSupport p, ∀ j, j ≤ i → j ∈ positiveSupport p :=
    fun i hi j hj => mem_positiveSupport.mpr ((mem_positiveSupport.mp hi).trans_le (hs hj))
  funext i
  have h₁ := mem_initial_of_lower hx i
  have h₂ := mem_initial_of_lower hu i
  rw [mem_massClass, ht.2.2.1] at h₁
  rw [mem_positiveSupport, ht.support_card] at h₂
  unfold rankedMass
  split
  · exact h₁.mpr (by assumption)
  next hn =>
    split
    next hi =>
      exact ((ht.2.2.2.2 i).resolve_left (mt h₁.mp hn)).resolve_right (h₂.mpr hi).ne'
    next hi =>
      exact le_antisymm (le_of_not_gt (mt h₂.mp hi)) (ht.nonneg i)


theorem rankedMass_two (hkl : k+l ≤ n) (hy : 0 < y) (hxy : y < x) :
    TwoMass (rankedMass n k l x y) k l x y := by
  have hx := hy.trans hxy
  have hk : k ≤ n := (Nat.le_add_right k l).trans hkl
  have hs : initialLabels n k ⊆ initialLabels n (k+l) :=
    fun _ hi => mem_initialLabels.mpr ((mem_initialLabels.mp hi).trans_le (Nat.le_add_right k l))
  have hu : massClass (rankedMass n k l x y) x = initialLabels n k := by
    ext i
    rw [mem_massClass, mem_initialLabels]
    unfold rankedMass
    split
    next hi => simp [hi]
    next hi =>
      split <;> simp [hi, hxy.ne, hx.ne]
  have hv : massClass (rankedMass n k l x y) y =
      initialLabels n (k+l) \ initialLabels n k := by
    ext i
    rw [mem_massClass, mem_sdiff, mem_initialLabels, mem_initialLabels]
    unfold rankedMass
    split
    next hi => simp [hi, hxy.ne']
    next hi =>
      split
      next hj => simp [hi,hj]
      next hj => simp [hj,hy.ne]
  refine ⟨hy,hxy,?_,?_,?_⟩
  · rw [hu, card_initialLabels hk]
  · rw [hv, card_sdiff hs, card_initialLabels hkl, card_initialLabels hk, Nat.add_sub_cancel_left]
  intro i
  unfold rankedMass
  split
  · exact Or.inl rfl
  · right
    split <;> simp

theorem rankedMass_antitone (n k l : ℕ) (hy : 0 < y) (hxy : y < x) :
    Antitone (rankedMass n k l x y) := by
  intro i j hij
  have hv : i.val ≤ j.val := hij
  unfold rankedMass
  split_ifs <;> first | omega | linarith

end Selection
