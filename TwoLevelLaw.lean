import TwoLevelProfile
import TwoLevelBlocks

/-! Exact inverse classification on every two-level stratum. No extremizer
is assumed in the derivation. All labels and multiplicities are arbitrary. -/
noncomputable section
open Finset
namespace Selection
variable {n k l : ℕ} {p q : Fin n → ℝ} {x y α h : ℝ}

def positiveMasses (p : Fin n → ℝ) : Finset ℝ :=
  (positiveSupport p).image p

theorem mem_positiveMasses : x ∈ positiveMasses p ↔ ∃ i, 0 < p i ∧ p i = x := by
  simp only [positiveMasses, mem_image, mem_positiveSupport]

theorem TwoMass.masses (ht : TwoMass p k l x y) (hk : 0 < k) (hl : 0 < l) :
    positiveMasses p = {x,y} := by
  ext z
  rw [mem_positiveMasses, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (ht.2.2.2.2 i).imp_right fun h => h.resolve_right hi.ne'
  rintro (e|e) <;> subst z
  · obtain ⟨i,hi⟩ := card_pos.mp (ht.2.2.1.symm ▸ hk : 0 < (massClass p x).card)
    exact ⟨i,ht.px.trans_eq (mem_massClass.mp hi).symm,mem_massClass.mp hi⟩
  · obtain ⟨i,hi⟩ := card_pos.mp (ht.2.2.2.1.symm ▸ hl : 0 < (massClass p y).card)
    exact ⟨i,ht.1.trans_eq (mem_massClass.mp hi).symm,mem_massClass.mp hi⟩

theorem twoMasses_iff (hp : Law p) :
    (positiveMasses p).card = 2 ↔
      ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k+l ≤ n ∧ TwoPattern p k l := by
  constructor
  · intro h
    obtain ⟨u,v,hne,he⟩ := card_eq_two.mp h
    obtain ⟨x,y,hxy,hp'⟩ : ∃ x y, y < x ∧ positiveMasses p = {x,y} := by
      rcases lt_or_gt_of_ne hne with huv | huv
      · exact ⟨v,u,huv,he.trans (pair_comm _ _)⟩
      exact ⟨u,v,huv,he⟩
    obtain ⟨i,_,hi⟩ := mem_positiveMasses.mp (show x ∈ positiveMasses p by simp [hp'])
    obtain ⟨j,hj',hj⟩ := mem_positiveMasses.mp (show y ∈ positiveMasses p by simp [hp'])
    have ht : TwoMass p (massClass p x).card (massClass p y).card x y := by
      refine ⟨hj'.trans_eq hj,hxy,rfl,rfl,?_⟩
      intro t
      rcases (hp.1 t).eq_or_lt with hz | hz
      · exact Or.inr (Or.inr hz.symm)
      have hm := (mem_positiveMasses (p := p) (x := p t)).mpr ⟨t,hz,rfl⟩
      rw [hp',mem_insert,mem_singleton] at hm
      exact hm.imp_right Or.inl
    refine ⟨_,_,card_pos.mpr ⟨i,mem_massClass.mpr hi⟩,card_pos.mpr ⟨j,mem_massClass.mpr hj⟩,
      ?_,x,y,ht⟩
    rw [← ht.support_card]
    simpa using (positiveSupport p).card_le_univ
  rintro ⟨k,l,hk,hl,_,x,y,ht⟩
  rw [ht.masses hk hl, card_insert_of_not_mem (by simpa using ht.2.1.ne'), card_singleton]

def TwoRoot (k l : ℕ) (α h a : ℝ) : Prop :=
  a ∈ Set.Ioo ((k:ℝ)/(k+l)) 1 ∧ twoPower k l α a = Real.exp ((1-α)*h)

theorem TwoMass.root (ht : TwoMass p k l x y) (hk : 0 < k) (hl : 0 < l)
    (hα : 1 < α) (hp : Law p) (he : entropy α p = h) :
    ∃ a, TwoRoot k l α h a ∧ x = a/k ∧ y = (1-a)/l := by
  have K : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have L : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ht' := ht.total.mp hp
  have hx : x = ((k:ℝ)*x)/k := (eq_div_iff K.ne').mpr (mul_comm _ _)
  have hy : y = (1-(k:ℝ)*x)/l := (eq_div_iff L.ne').mpr (by linarith)
  refine ⟨(k:ℝ)*x,⟨⟨?_,?_⟩,?_⟩,hx,hy⟩
  · rw [← twoPower_order hk hl, ← hx, ← hy]
    exact ht.2.1
  · linarith [mul_pos L ht.1]
  · have hs := ht.sum (fun s => s ^ α) (Real.zero_rpow (show α ≠ 0 by linarith))
    rw [twoPower, ← hx, ← hy]
    exact hs.symm.trans ((entropy_fiber_eq_power hp hα h).mp he)


variable {a : ℝ}

theorem TwoRoot.small (ha : TwoRoot k l α h a) (hl : 0 < l) :
    0 < (1-a)/(l:ℝ) :=
  div_pos (sub_pos.mpr ha.1.2) (Nat.cast_pos.mpr hl)

theorem TwoRoot.order (ha : TwoRoot k l α h a) (hk : 0 < k) (hl : 0 < l) :
    (1-a)/(l:ℝ) < a/(k:ℝ) :=
  (twoPower_order hk hl).mpr ha.1.1

theorem TwoRoot.realize (ha : TwoRoot k l α h a) (hk : 0 < k) (hl : 0 < l)
    (hα : 1 < α) (ht : TwoMass p k l (a/k) ((1-a)/l)) :
    Law p ∧ entropy α p = h := by
  have K : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have L : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hp : Law p := ht.total.mpr (by
    rw [mul_div_cancel₀ _ K.ne',mul_div_cancel₀ _ L.ne']
    ring)
  refine ⟨hp,(entropy_fiber_eq_power hp hα h).mpr ?_⟩
  exact (ht.sum (fun s => s ^ α) (Real.zero_rpow (show α ≠ 0 by linarith))).trans ha.2

theorem TwoRoot.identify (ha : TwoRoot k l α h a) (hk : 0 < k) (hl : 0 < l)
    (hα : 1 < α) (ht : TwoMass p k l x y) (hp : Law p) (he : entropy α p = h) :
    x = a/k ∧ y = (1-a)/l := by
  obtain ⟨b,hb,hx,hy⟩ := ht.root hk hl hα hp he
  have hba := (twoPower_strict hk hl hα).injOn
    (Set.Ioo_subset_Icc_self hb.1) (Set.Ioo_subset_Icc_self ha.1) (hb.2.trans ha.2.symm)
  rw [←hba]
  exact ⟨hx,hy⟩

theorem TwoRoot.ranked (ha : TwoRoot k l α h a) (hk : 0 < k) (hl : 0 < l)
    (hn : k+l ≤ n) : TwoMass (rankedMass n k l (a/k) ((1-a)/l)) k l (a/k) ((1-a)/l) :=
  rankedMass_two hn (ha.small hl) (ha.order hk hl)


/-- For positive multiplicities and dimension n the entropy test is both
necessary and sufficient. The lower bound is strict even if l = 1. -/
theorem twoPattern_feasible (n : ℕ) (hk : 0 < k) (hl : 0 < l) (hα : 1 < α) :
    (∃ p : Fin n → ℝ, Law p ∧ entropy α p = h ∧ TwoPattern p k l) ↔
      k+l ≤ n ∧ Real.log k < h ∧ h < Real.log ((k:ℝ)+l) := by
  constructor
  · rintro ⟨p,hp,he,x,y,ht⟩
    obtain ⟨a,ha,_⟩ := ht.root hk hl hα hp he
    refine ⟨?_,twoPower_range hk hl hα ha.1 ha.2⟩
    rw [← ht.support_card]
    simpa using (positiveSupport p).card_le_univ
  rintro ⟨hn,lo,hi⟩
  obtain ⟨a,ha,_⟩ := twoPower_unique hk hl hα lo hi
  have ha' : TwoRoot k l α h a := ha
  have ht := ha'.ranked hk hl hn
  obtain ⟨hp,he⟩ := ha'.realize hk hl hα ht
  exact ⟨_,hp,he,_,_,ht⟩

theorem TwoRoot.orbit (ha : TwoRoot k l α h a) (hk : 0 < k) (hl : 0 < l)
    (hn : k+l ≤ n) (hα : 1 < α) :
    (Law p ∧ entropy α p = h ∧ TwoPattern p k l) ↔
      ∃ σ : Equiv.Perm (Fin n), p = rankedMass n k l (a/k) ((1-a)/l) ∘ σ := by
  have hr := ha.ranked hk hl hn
  constructor
  · rintro ⟨hp,he,x,y,ht⟩
    obtain ⟨hx,hy⟩ := ha.identify hk hl hα ht hp he
    rw [hx,hy] at ht
    exact hr.permutation ht
  rintro ⟨σ,rfl⟩
  have ht := hr.perm σ
  obtain ⟨hp,he⟩ := ha.realize hk hl hα ht
  exact ⟨hp,he,_,_,ht⟩

theorem TwoRoot.sorted_iff (ha : TwoRoot k l α h a) (hk : 0 < k) (hl : 0 < l)
    (hn : k+l ≤ n) (hα : 1 < α) :
    (Law p ∧ entropy α p = h ∧ TwoPattern p k l ∧ Antitone p) ↔
      p = rankedMass n k l (a/k) ((1-a)/l) := by
  constructor
  · rintro ⟨hp,he,⟨x,y,ht⟩,hs⟩
    obtain ⟨hx,hy⟩ := ha.identify hk hl hα ht hp he
    rw [hx,hy] at ht
    exact ht.ranked hs
  rintro rfl
  have ht := ha.ranked hk hl hn
  obtain ⟨hp,he⟩ := ha.realize hk hl hα ht
  exact ⟨hp,he,⟨_,_,ht⟩,rankedMass_antitone _ _ _ (ha.small hl) (ha.order hk hl)⟩

/-- Each admissible pair of multiplicities determines exactly one sorted
law. Its permutations exhaust the entire corresponding entropy stratum. -/
theorem twoPattern_classification (hk : 0 < k) (hl : 0 < l)
    (hn : k+l ≤ n) (hα : 1 < α) (lo : Real.log k < h) (hi : h < Real.log ((k:ℝ)+l)) :
    ∃! p : Fin n → ℝ, Law p ∧ entropy α p = h ∧ TwoPattern p k l ∧ Antitone p ∧
      ∀ q, (Law q ∧ entropy α q = h ∧ TwoPattern q k l) ↔
        ∃ σ : Equiv.Perm (Fin n), q = p ∘ σ := by
  obtain ⟨a,ha,_⟩ := twoPower_unique hk hl hα lo hi
  have ha' : TwoRoot k l α h a := ha
  obtain ⟨hp,he,ht,hs⟩ := (ha'.sorted_iff hk hl hn hα).mpr rfl
  refine ⟨_,⟨hp,he,ht,hs,fun _ => ha'.orbit hk hl hn hα⟩,?_⟩
  rintro q ⟨hq,hq',htq,hsq,_⟩
  exact (ha'.sorted_iff hk hl hn hα).mp ⟨hq,hq',htq,hsq⟩

end Selection
