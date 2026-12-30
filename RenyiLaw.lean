import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Selection

/-! Finite probability laws with arbitrary zero coordinates, and their Rényi entropy. -/

def Law {n : ℕ} (p : Fin n → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def entropy {n : ℕ} (α : ℝ) (p : Fin n → ℝ) : ℝ :=
  Real.log (∑ i, p i ^ α) / (1-α)

def positiveSupport {n : ℕ} (p : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter (fun i => 0 < p i)

variable {n : ℕ} {p : Fin n → ℝ} {α : ℝ}

theorem mem_positiveSupport {i : Fin n} : i ∈ positiveSupport p ↔ 0 < p i := by
  simp [positiveSupport]

theorem sum_positiveSupport (hp : Law p) : ∑ i ∈ positiveSupport p, p i = 1 :=
  (sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (hp.1 i) (Ne.symm h))).trans hp.2

theorem support_pos (hp : Law p) : 0 < (positiveSupport p).card :=
  card_pos.mpr (nonempty_of_sum_ne_zero ((sum_positiveSupport hp).trans_ne one_ne_zero))

theorem law_le_one (hp : Law p) (i : Fin n) : p i ≤ 1 :=
  (single_le_sum (s := univ) (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

theorem power_sum_pos (hp : Law p) (α : ℝ) : 0 < ∑ i, p i ^ α := by
  obtain ⟨i, hi⟩ := card_pos.mp (support_pos hp)
  exact (Real.rpow_pos_of_pos (mem_positiveSupport.mp hi) α).trans_le
    (single_le_sum (s := univ) (f := fun j => p j ^ α)
      (fun j _ => Real.rpow_nonneg (hp.1 j) α) (mem_univ i))

theorem power_sum_le_one (hp : Law p) (ha : 1 < α) : ∑ i, p i ^ α ≤ 1 :=
  (sum_le_sum (s := univ) (fun i _ =>
    Real.rpow_le_self_of_le_one (hp.1 i) (law_le_one hp i) ha.le)).trans_eq hp.2

theorem entropy_nonneg (hp : Law p) (ha : 1 < α) : 0 ≤ entropy α p :=
  div_nonneg_of_nonpos (Real.log_nonpos (power_sum_pos hp α).le
    (power_sum_le_one hp ha)) (sub_nonpos.mpr ha.le)

theorem entropy_fiber_eq_power (hp : Law p) (ha : 1 < α) (h : ℝ) :
    entropy α p = h ↔ ∑ i, p i ^ α = Real.exp ((1-α)*h) := by
  rw [entropy, div_eq_iff (sub_neg.mpr ha).ne, mul_comm h,
    ← Real.log_injOn_pos.eq_iff (power_sum_pos hp α) (Real.exp_pos _), Real.log_exp]

/-- Jensen's bound, applied to the exact positive support. The equality case
does not require a full-support assumption. -/
theorem support_power_bound (hp : Law p) (ha : 1 < α) :
    ((positiveSupport p).card : ℝ) ^ (1-α) ≤ ∑ i, p i ^ α ∧
    (((positiveSupport p).card : ℝ) ^ (1-α) = ∑ i, p i ^ α ↔
      ∀ i ∈ positiveSupport p, p i = ((positiveSupport p).card : ℝ)⁻¹) := by
  let s := positiveSupport p
  let k : ℝ := s.card
  have hk : 0 < k := Nat.cast_pos.mpr (support_pos hp)
  have hw : ∀ i ∈ s, 0 < (fun _ : Fin n => k⁻¹) i := fun _ _ => inv_pos.mpr hk
  have hw1 : ∑ _i ∈ s, k⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk.ne'
  have hd : ∀ i ∈ s, p i ∈ Set.Ici (0:ℝ) := fun i _ => hp.1 i
  have hj := (strictConvexOn_rpow ha).convexOn.map_sum_le
    (w := fun _ : Fin n => k⁻¹) (fun i hi => (hw i hi).le) hw1 hd
  have he := (strictConvexOn_rpow ha).map_sum_eq_iff hw hw1 hd
  have hs : ∑ i ∈ s, p i = 1 := sum_positiveSupport hp
  have hr : ∑ i ∈ s, p i ^ α = ∑ i, p i ^ α := by
    apply sum_filter_of_ne
    intro i _ h
    by_contra hn
    have hi := le_antisymm (not_lt.mp hn) (hp.1 i)
    exact h (hi ▸ Real.zero_rpow (by linarith : α ≠ 0))
  have hn : k⁻¹ ^ α = k⁻¹ * k ^ (1-α) := by
    rw [Real.inv_rpow hk.le, Real.rpow_sub hk, Real.rpow_one, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  simp only [smul_eq_mul, ← mul_sum, hs, mul_one, hr, hn] at hj he
  exact ⟨(mul_le_mul_left (inv_pos.mpr hk)).mp hj, by
    rw [← he]
    exact (mul_right_inj' (inv_pos.mpr hk).ne').symm⟩

theorem entropy_le_log_support (hp : Law p) (ha : 1 < α) :
    entropy α p ≤ Real.log (positiveSupport p).card := by
  have hk : 0 < ((positiveSupport p).card : ℝ) := Nat.cast_pos.mpr (support_pos hp)
  rw [entropy, div_le_iff_of_neg (sub_neg.mpr ha), mul_comm, ← Real.log_rpow hk]
  exact Real.log_le_log (Real.rpow_pos_of_pos hk _) (support_power_bound hp ha).1

theorem entropy_eq_log_support_iff (hp : Law p) (ha : 1 < α) :
    entropy α p = Real.log (positiveSupport p).card ↔
      ∀ i ∈ positiveSupport p, p i = ((positiveSupport p).card : ℝ)⁻¹ := by
  have hk : 0 < ((positiveSupport p).card : ℝ) := Nat.cast_pos.mpr (support_pos hp)
  rw [entropy, div_eq_iff (sub_neg.mpr ha).ne, mul_comm, ← Real.log_rpow hk,
    Real.strictMonoOn_log.eq_iff_eq (power_sum_pos hp α) (Real.rpow_pos_of_pos hk _),
    eq_comm, (support_power_bound hp ha).2]

theorem entropy_le_log (hp : Law p) (ha : 1 < α) :
    entropy α p ≤ Real.log n := by
  apply (entropy_le_log_support hp ha).trans
  apply Real.log_le_log (Nat.cast_pos.mpr (support_pos hp))
  exact Nat.cast_le.mpr (by simpa using (positiveSupport p).card_le_univ)

theorem entropy_support_lower_bound (hp : Law p) (ha : 1 < α) :
    ⌈Real.exp (entropy α p)⌉₊ ≤ (positiveSupport p).card := by
  have hk : 0 < ((positiveSupport p).card : ℝ) := Nat.cast_pos.mpr (support_pos hp)
  exact Nat.ceil_le.mpr ((Real.exp_le_exp.mpr (entropy_le_log_support hp ha)).trans_eq
    (Real.exp_log hk))

theorem entropy_continuousOn (n : ℕ) (ha : 1 < α) :
    ContinuousOn (entropy (n := n) α) {p | Law p} := by
  have h : Continuous (fun p : Fin n → ℝ => ∑ i, p i ^ α) :=
    continuous_finset_sum _ fun i _ =>
      (Real.continuous_rpow_const (by linarith : 0 ≤ α)).comp (continuous_apply i)
  exact (h.continuousOn.log (fun _ hp => (power_sum_pos hp α).ne')).div_const _

theorem entropy_fiber_compact (n : ℕ) (ha : 1 < α) (h : ℝ) :
    IsCompact {p : Fin n → ℝ | Law p ∧ entropy α p = h} := by
  have hc : IsCompact {p : Fin n → ℝ | Law p} := isCompact_stdSimplex (Fin n)
  exact hc.of_isClosed_subset
    (hc.isClosed.isClosed_eq (entropy_continuousOn n ha) (continuousOn_const (c := h)))
    (fun _ hx => hx.1)

theorem entropy_eq_zero_iff (hp : Law p) (ha : 1 < α) :
    entropy α p = 0 ↔ (positiveSupport p).card = 1 := by
  constructor
  · intro h
    have hs : ∑ i, p i ^ α = ∑ i, p i := by
      rw [hp.2, (entropy_fiber_eq_power hp ha 0).mp h, mul_zero, Real.exp_zero]
    have he := (sum_eq_sum_iff_of_le (s := univ) (f := fun i => p i ^ α)
      (g := p) (fun i _ => Real.rpow_le_self_of_le_one (hp.1 i) (law_le_one hp i) ha.le)).mp hs
    have hc : ((positiveSupport p).card : ℝ) = 1 := by
      calc
        _ = ∑ _i ∈ positiveSupport p, (1 : ℝ) := by simp
        _ = ∑ i ∈ positiveSupport p, p i := by
          apply sum_congr rfl
          intro i hi
          symm
          by_contra hne
          exact (Real.rpow_lt_self_of_lt_one (mem_positiveSupport.mp hi)
            (lt_of_le_of_ne (law_le_one hp i) hne) ha).ne (he i (mem_univ i))
        _ = 1 := sum_positiveSupport hp
    exact_mod_cast hc
  · intro h
    exact le_antisymm (by simpa [h] using entropy_le_log_support hp ha) (entropy_nonneg hp ha)

theorem entropy_eq_log_iff (hp : Law p) (ha : 1 < α) :
    entropy α p = Real.log n ↔ ∀ i, p i = (n : ℝ)⁻¹ := by
  have hle : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
  have hs : 0 < ((positiveSupport p).card : ℝ) := Nat.cast_pos.mpr (support_pos hp)
  have hn : 0 < (n : ℝ) := hs.trans_le (Nat.cast_le.mpr hle)
  constructor
  · intro h
    have he : entropy α p = Real.log (positiveSupport p).card :=
      le_antisymm (entropy_le_log_support hp ha)
        (h.symm ▸ Real.log_le_log hs (Nat.cast_le.mpr hle))
    have hc : (positiveSupport p).card = n :=
      Nat.cast_injective (Real.log_injOn_pos hs hn (he.symm.trans h))
    have hu := (positiveSupport p).card_eq_iff_eq_univ.mp (by simpa using hc)
    have heq := (entropy_eq_log_support_iff hp ha).mp he
    simpa [hu] using heq
  · intro h
    have hu : positiveSupport p = univ := by
      ext i
      simp [mem_positiveSupport, h, inv_pos.mpr hn]
    have he : entropy α p = Real.log (positiveSupport p).card :=
      (entropy_eq_log_support_iff hp ha).mpr (by simpa [hu] using h)
    simpa [hu] using he

theorem support_point_mass (i : Fin n) :
    positiveSupport (fun j => if i = j then 1 else 0) = {i} := by
  ext j
  by_cases hij : i = j
  · simp [mem_positiveSupport, hij]
  · simp [mem_positiveSupport, hij, Ne.symm hij]

/-- Every intermediate entropy is attained, including both endpoints, for n ≥ 1. -/
theorem entropy_attainable_iff (hn : 0 < n) (ha : 1 < α) (h : ℝ) :
    (∃ p : Fin n → ℝ, Law p ∧ entropy α p = h) ↔ h ∈ Set.Icc 0 (Real.log n) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨entropy_nonneg hp ha, entropy_le_log hp ha⟩
  · intro hh
    let i : Fin n := ⟨0, hn⟩
    let q : Fin n → ℝ := fun j => if i = j then 1 else 0
    let u : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
    have hq : Law q := ite_eq_mem_stdSimplex ℝ i
    have hu : Law u := by
      refine ⟨fun _ => (inv_pos.mpr (Nat.cast_pos.mpr hn)).le, ?_⟩
      simp only [u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne'
    have hq0 : entropy α q = 0 :=
      (entropy_eq_zero_iff hq ha).mpr (card_eq_one.mpr ⟨i, support_point_mass i⟩)
    have hu1 := (entropy_eq_log_iff hu ha).mpr (fun _ => rfl)
    have hc : IsPreconnected {p : Fin n → ℝ | Law p} :=
      (convex_stdSimplex ℝ (Fin n)).isPreconnected
    exact hc.intermediate_value (a := q) (b := u) hq hu (entropy_continuousOn n ha)
      (by rw [hq0, hu1]; exact hh)

/-- Existence on the entire entropy fiber, even where optimal laws lose support. -/
theorem entropy_fiber_extrema (hn : 0 < n) (ha : 1 < α) {h : ℝ}
    (hh : h ∈ Set.Icc 0 (Real.log n)) {F : (Fin n → ℝ) → ℝ}
    (hF : ContinuousOn F {p | Law p ∧ entropy α p = h}) :
    ∃ p q : Fin n → ℝ, Law p ∧ entropy α p = h ∧ Law q ∧ entropy α q = h ∧
      ∀ r, Law r → entropy α r = h → F p ≤ F r ∧ F r ≤ F q := by
  have hc := entropy_fiber_compact n ha h
  have he : {p : Fin n → ℝ | Law p ∧ entropy α p = h}.Nonempty :=
    (entropy_attainable_iff hn ha h).mpr hh
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn he hF
  obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn he hF
  exact ⟨p, q, hp.1, hp.2, hq.1, hq.2, fun r hr hr' => by
    have hm : r ∈ {p : Fin n → ℝ | Law p ∧ entropy α p = h} := ⟨hr, hr'⟩
    exact ⟨hmin hm, hmax hm⟩⟩

/-- Prescribed support with one distinguished coordinate and a constant tail. -/
theorem entropy_on_support {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (ha : 1 < α) {h : ℝ} (hh : 0 < h) (hle : h ≤ Real.log s.card) :
    ∃ p : Fin n → ℝ, Law p ∧ positiveSupport p = s ∧ entropy α p = h ∧
      ∃ x y : ℝ, 0 < y ∧ y ≤ x ∧ ∀ j ∈ s, p j = if i = j then x else y := by
  have hk : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩)
  let q : Fin n → ℝ := fun j => if i = j then 1 else 0
  let u : Fin n → ℝ := fun j => if j ∈ s then (s.card : ℝ)⁻¹ else 0
  have hq : Law q := ite_eq_mem_stdSimplex ℝ i
  have hu : Law u := by
    constructor
    · intro j
      by_cases hj : j ∈ s
      · simp [u, hj]
      · simp [u, hj]
    · simp [u, ← sum_filter, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
  have hus : positiveSupport u = s := by
    ext j
    by_cases hj : j ∈ s <;> simp [mem_positiveSupport, u, hj, inv_pos.mpr hk]
  have hq0 : entropy α q = 0 :=
    (entropy_eq_zero_iff hq ha).mpr (card_eq_one.mpr ⟨i, support_point_mass i⟩)
  have hu1 : entropy α u = Real.log s.card := by
    have he := entropy_eq_log_support_iff hu ha
    rw [hus] at he
    exact he.mpr (fun j hj => by simp [u, hj])
  have sub : segment ℝ q u ⊆ {p | Law p} := (convex_stdSimplex ℝ (Fin n)).segment_subset hq hu
  have hc : IsPreconnected (segment ℝ q u) := (convex_segment (𝕜 := ℝ) q u).isPreconnected
  have hmid := hc.intermediate_value (left_mem_segment ℝ q u) (right_mem_segment ℝ q u)
    ((entropy_continuousOn n ha).mono sub)
  obtain ⟨p, hp, he⟩ := hmid (show h ∈ Set.Icc (entropy α q) (entropy α u) by
    rw [hq0, hu1]; exact ⟨hh.le, hle⟩)
  have hp' : Law p := sub hp
  obtain ⟨a, b, ha0, hb0, hab, rfl⟩ := hp
  have hb : 0 < b := by
    apply lt_of_le_of_ne hb0
    intro h0
    have ha1 : a = 1 := by linarith
    rw [← h0, ha1, zero_smul, one_smul, add_zero, hq0] at he
    exact hh.ne he
  refine ⟨_, hp', ?_, he, a + b * (s.card : ℝ)⁻¹, b * (s.card : ℝ)⁻¹,
    mul_pos hb (inv_pos.mpr hk), le_add_of_nonneg_left ha0, ?_⟩
  · ext j
    rw [mem_positiveSupport, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hj : j ∈ s
    · exact iff_of_true (add_pos_of_nonneg_of_pos (mul_nonneg ha0 (hq.1 j))
        (mul_pos hb (mem_positiveSupport.mp (hus.symm ▸ hj)))) hj
    · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      simp [u, q, hj, hij]
  · intro j hj
    by_cases hij : i = j <;> simp [q, u, hj, hij]

/-- Exact feasibility criterion for a prescribed positive support. -/
theorem entropy_support_iff (s : Finset (Fin n)) (ha : 1 < α) (h : ℝ) :
    (∃ p : Fin n → ℝ, Law p ∧ positiveSupport p = s ∧ entropy α p = h) ↔
      (h = 0 ∧ s.card = 1) ∨ (0 < h ∧ h ≤ Real.log s.card) := by
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    rcases (entropy_nonneg hp ha).eq_or_lt with he | hl
    · exact Or.inl ⟨he.symm, (entropy_eq_zero_iff hp ha).mp he.symm⟩
    · exact Or.inr ⟨hl, entropy_le_log_support hp ha⟩
  · rintro (⟨rfl, hc⟩ | ⟨hh, hle⟩)
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hc
      let q : Fin n → ℝ := fun j => if i = j then 1 else 0
      have hq : Law q := ite_eq_mem_stdSimplex ℝ i
      have hqs : positiveSupport q = {i} := support_point_mass i
      exact ⟨q, hq, hqs, (entropy_eq_zero_iff hq ha).mpr (by rw [hqs, card_singleton])⟩
    · have hs : 0 < s.card := Nat.pos_of_ne_zero fun h0 => by
        simpa [h0] using hh.trans_le hle
      obtain ⟨i, hi⟩ := card_pos.mp hs
      obtain ⟨p, hp, hps, he, _⟩ := entropy_on_support hi ha hh hle
      exact ⟨p, hp, hps, he⟩

end Selection
