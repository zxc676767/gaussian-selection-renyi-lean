import D16Tangent
import EdgeLocation

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

variable {T η b p q x y : ℝ}

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_profile_tiny_exclusion (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 2 ≤ (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 3.75 ≤ x+y) (huq : q ≤ 1) :
    ¬D16 α u c := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  intro hdia
  have ha : 1 < α := by linarith
  have hne : i ≠ j := by intro e; subst j; linarith
  have hij : u i ≠ u j := by
    rw [h1,h3]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  have hm' : 0 < (middleLabels (positiveSupport u) i j).card := by omega
  obtain ⟨_,hr,hU,hS,hV⟩ :=
    profile_labels hs hi hj hne hm' hb hc hc0 hc1 hc2 h1 h2 h3
  obtain ⟨hyq,hsq,hvq⟩ := profile_tiny_geometry hs.law hx hy huq hM hr
  have hrq : 12*(y/x) ≤ q := by
    rw [← mul_div_assoc, div_le_iff₀ hx]
    have h3 : 3 ≤ x := by linarith only [hyq,hgap,huq]
    linarith only [mul_le_mul_of_nonneg_left h3 hq.le,hyq,hq]
  let Λ := T*(α-1)*b^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT (sub_pos.mpr ha)) (rpow_pos_of_pos hb _)
  have hbot := hc j hj
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  have hM' : (2:ℝ) ≤ (middleLabels (positiveSupport u) i j).card := by exact_mod_cast hm
  have hlt := profile_tiny_defect (by linarith : 0.1 ≤ α-1) ha' hp hy hq huq
    (div_pos hy hx) hrq (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0)
    (gaussianM_pos hs.law c (x+y)) hΛ hM' hyq hsq hvq hy'
  exact (not_le_of_gt hlt) (hs.d16_defects ha hdia hc hi hj hne rfl hb
    (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
    (by linarith) hT hij htang ⟨h1,hU⟩ hS ⟨h3,hV⟩)

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_edge_strip (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ x+y)
    (hdia : D16 α u c) :
    10.5 < q ∧
    ((middleLabels (positiveSupport u) i j).card = 1 →
      16 < q ∧ x^2*exp q < 250*q^2 ∧ x < 0.1) ∧
    (20 ≤ q → x^2*exp q < 250*q^2 ∧ x < 0.1) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have ha : 1 < α := by linarith
  have hβ : 0.1 ≤ α-1 := by linarith
  have hne : i ≠ j := by intro e; subst j; linarith
  have hij : u i ≠ u j := by
    rw [h1,h3]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  obtain ⟨_,hr,hU,hS,hV⟩ :=
    profile_labels hs hi hj hne hm hb hc hc0 hc1 hc2 h1 h2 h3
  obtain ⟨hsq,hvq⟩ := edge_moments hs.law hi hj hne hx hy hc2 hr
  let Λ := T*(α-1)*b^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT (sub_pos.mpr ha)) (rpow_pos_of_pos hb _)
  have hbot := hc j hj
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  let m := ((middleLabels (positiveSupport u) i j).card : ℝ)
  have hm1 : 1 ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ (middleLabels (positiveSupport u) i j).card by omega)
  have hm0 : 0 < m := by linarith only [hm1]
  have hfail : ¬edgePass (α-1) q (y/x) m y (gaussianM u c (x+y)) := by
    intro hpass
    have hlt := edge_pass_defect hβ ha' hp hy hq (gaussianM_pos hs.law c x)
      (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
      hΛ hm0 hsq hy' hpass
    exact (not_le_of_gt hlt) (hs.d16_defects ha hdia hc hi hj hne rfl hb
      (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
      hm0 hT hij htang ⟨h1,hU⟩ hS ⟨h3,hV⟩)
  have hquad := score_gap_quadratic hs hx hy hr
  have hgen : y*gaussianM u c (x+y) ≤ q+y^2/2 := by
    linarith only [hvq,mul_nonneg
      (show 0 ≤ 1/((positiveSupport u).card : ℝ) by positivity) (sq_nonneg y)]
  have htail (hl : 20 ≤ q) : x^2*exp q < 250*q^2 ∧ x < 0.1 := by
    have ht : x^2*exp q < 250*q^2 := by
      by_contra! hbad
      exact hfail (edge_tail_window hβ ha' (by linarith) hx hm1
        (Or.inr ⟨hl,by linarith only [hgen,hquad]⟩) hquad hbad)
    exact ⟨ht,edge_narrow (by linarith) ht⟩
  by_cases hN : (middleLabels (positiveSupport u) i j).card = 1
  · have hn : (positiveSupport u).card = 3 := by
      have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
      simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
      norm_num at hg
      exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
    have hq1 := hs.profile_single_long hc hi hj hN hn hb hq hx hy hc0 hc1 hc2 h1 h2 h3 hM hal
    have hv : y*gaussianM u c (x+y) ≤ q+y^2/3 := by
      rw [hn] at hvq
      norm_num at hvq
      linarith only [hvq]
    have hq16 : 16 < q := by
      by_contra! hu
      obtain ⟨_,_,_,hv0⟩ := hs.price
      have h0 := triad_score_cap hs.law hn (v := c) (fun k hk => (hv0 k hk).1)
      obtain ⟨hg,hy1,hy2⟩ := triad_geometry hs.law hn (mem_positiveSupport.mp hj) hx hy hc2 h0 hM hr hu
      exact hfail (edge_single_window hβ ha' hq1.le hx hy hg hm1 hv hy1 hy2)
    have ht : x^2*exp q < 250*q^2 := by
      by_contra! hbad
      exact hfail (edge_tail_window hβ ha' hq16.le hx hm1
        (Or.inl (by linarith only [hv,hquad])) hquad hbad)
    exact ⟨by linarith only [hq16],fun _ => ⟨hq16,ht,edge_narrow hq16.le ht⟩,htail⟩
  have hm2 : 2 ≤ (middleLabels (positiveSupport u) i j).card := by omega
  have hq1 : 1 < q := lt_of_not_ge fun hu =>
    hs.d16_profile_tiny_exclusion hal ha' hc hT hi hj hm2 hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3
      hM (hgap hm2) hu hdia
  refine ⟨?_,fun h => (hN h).elim,htail⟩
  by_contra! hu
  obtain ⟨hy1,hy2⟩ := Profiles.scoreGapSmall hx hy (gaussianLogGap_deriv hs.law c)
    (gaussianM_pos hs.law c) (gaussianM_difference hs.law c) hM hr hu
  have hm' : 2 ≤ m := by unfold m; exact_mod_cast hm2
  exact hfail (edge_many_window hβ ha' hq1.le hu hx hy (hgap hm2) hm' hgen hy1 hy2)

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_edge_data (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ x+y)
    (hdia : D16 α u c) :
    EdgeData u c i j (α-1) p q x y (T*(α-1)*b^(α-1)) b := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have ha : 1 < α := by linarith
  have hβ : 0.1 ≤ α-1 := by linarith
  have hne : i ≠ j := by intro e; subst j; linarith
  have hij : u i ≠ u j := by
    rw [h1,h3]
    exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith : -q < p)) hb).ne'
  obtain ⟨hl,hr,hU,hS,hV⟩ :=
    profile_labels hs hi hj hne hm hb hc hc0 hc1 hc2 h1 h2 h3
  obtain ⟨_,hvq⟩ := edge_moments hs.law hi hj hne hx hy hc2 hr
  let Λ := T*(α-1)*b^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT (sub_pos.mpr ha)) (rpow_pos_of_pos hb _)
  have hbot := hc j hj
  rw [hc2,h3,endpoint_power hb,mul_neg] at hbot
  have hy' : (α-1)*y = Λ*(1 - exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hbot,congrArg ((α-1)*·) hc1]
  have htang : c i*(y/x) - (η + T*b^(α-1))*(1+y/x) + c j = 0 := by
    rw [hc0,hc1,hc2]
    field_simp
    ring
  let m := ((middleLabels (positiveSupport u) i j).card : ℝ)
  have hm1 : 1 ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ (middleLabels (positiveSupport u) i j).card by omega)
  have hm0 : 0 < m := by linarith only [hm1]
  obtain ⟨hlo,hmid,hlarge⟩ := hs.d16_edge_strip hal ha' hc hT hi hj hm hb hp hq hx hy hc0 hc1
    hc2 h1 h2 h3 hM hgap hdia
  have hmid' (k : Fin n) (hk : k ∈ middleLabels (positiveSupport u) i j) :
      k ∈ positiveSupport u ∧ c k = -x := by
    have he := h2 k hk
    simp only [middleLabels,Finset.mem_erase] at hk
    exact ⟨hk.2.2,by rw [hc k hk.2.2,he,hc1]⟩
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hm
  obtain ⟨hpk,hck⟩ := hmid' k hk
  obtain ⟨hbase,hinit⟩ := edge_rate hs hi hpk hc0 hck hx hl
  have htop := hc i hi
  rw [hc0,h1,endpoint_power hb] at htop
  have hx' : (α-1)*x = Λ*(exp ((α-1)*p)-1) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) htop,congrArg ((α-1)*·) hc1]
  have hquad := score_gap_quadratic hs hx hy hr
  have ht := hs.d16_defects ha hdia hc hi hj hne rfl hb
    (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
    hm0 hT hij htang ⟨h1,hU⟩ hS ⟨h3,hV⟩
  refine ⟨hs.law,hi,hj,hne,hb,hp,hx,hy,hlo,hβ,ha',hΛ,hx',hy',hl,hr,hbase,hinit,hM,
    ?_,hquad,hm1,?_,fun l h => (hmid' l h).2,h1,h2,h3,ht,?_⟩
  · by_cases hN : (middleLabels (positiveSupport u) i j).card = 1
    · obtain ⟨_,_,_,hv0⟩ := hs.price
      have hn : (positiveSupport u).card = 3 := by
        have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
        simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
        norm_num at hg
        exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
      have hu := triad_score_cap hs.law hn (v := c) (fun k hk => (hv0 k hk).1)
      have hd := edge_lipschitz hs.law hi hj hne hc2 hx hy
      rw [hn] at hd
      norm_num at hd
      linarith only [hd,hu,hM]
    exact hgap (by omega)
  · by_cases hN : (middleLabels (positiveSupport u) i j).card = 1
    · exact Or.inl hN
    right
    obtain ⟨l,hll,r,hrr,hlr⟩ := Finset.one_lt_card.mp
      (show 1 < (middleLabels (positiveSupport u) i j).card by omega)
    have hlb := h2 l hll
    have hrb := h2 r hrr
    have ht' := hs.d16_repeat (k := i) ha (show 0 < u l by rw [hlb];exact hb) hlr
      (hlb.trans hrb.symm) (by rw [hlb,h1];exact lt_mul_of_one_lt_right hb (one_lt_exp_iff.mpr hp))
      hdia hc
    rw [(hS l hll).2,hlb,rpow_sub_one hb.ne'] at ht'
    convert ht' using 1
    field_simp
    ring
  by_cases hN : (middleLabels (positiveSupport u) i j).card = 1
  · obtain ⟨h16,_,hnar⟩ := hmid hN
    have hn : (positiveSupport u).card = 3 := by
      have hg := grouped_diagonal hi hj hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
      simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
      norm_num at hg
      exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
    rw [hn] at hvq
    norm_num at hvq
    exact Or.inr ⟨h16.le,hnar,Or.inl (by linarith only [hvq,hquad])⟩
  rcases lt_or_ge q 20 with hlt|hge
  · exact Or.inl ⟨by omega,hlt⟩
  refine Or.inr ⟨by linarith only [hge],(hlarge hge).2,Or.inr ⟨hge,?_⟩⟩
  linarith only [hvq,hquad,mul_nonneg
    (show 0 ≤ 1/((positiveSupport u).card : ℝ) by positivity) (sq_nonneg y)]

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_edge_exclusion (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (ha' : α-1 ≤ 1/4)
    (hc : ∀ k ∈ positiveSupport u, c k = η + T*(u k)^(α-1)) (hT : 0 < T)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hm : 0 < (middleLabels (positiveSupport u) i j).card)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hc0 : c i = 0) (hc1 : η + T*b^(α-1) = -x) (hc2 : c j = -(x+y))
    (h1 : u i = b*exp p)
    (h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (h3 : u j = b*exp (-q))
    (hM : 5 ≤ gaussianM u c (x+y))
    (hgap : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ x+y)
    : ¬ D16 α u c := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  intro hdia
  have d := hs.d16_edge_data hal ha' hc hT hi hj hm hb hp hq hx hy hc0 hc1 hc2 h1 h2 h3 hM hgap hdia
  apply d.impossible
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hm
  have hk' : k ∈ positiveSupport u := by
    simp only [middleLabels,Finset.mem_erase] at hk
    exact hk.2.2
  have he := hs.mass k (mem_positiveSupport.mp hk')
  rw [d.hmid k hk,h2 k hk] at he
  exact he.symm

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_edge_location (hs : PriceSolution α h u c)
    (hal : 1.1 ≤ α) (hah : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    -c j < 10 ∧ (5 ≤ gaussianM u c (-c j) →
      4 ≤ (positiveSupport u).card ∧ -c j < 3.75) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have ha : 1 < α := by linarith
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hji := hjk.trans hki
  have hki' : k ≠ i := fun h => hki.ne (congrArg u h)
  have hkj : k ≠ j := fun h => hjk.ne (congrArg u h.symm)
  have hji' : j ≠ i := fun h => hji.ne (congrArg u h)
  have hmid : k ∈ middleLabels (positiveSupport u) i j := by
    simp only [middleLabels,Finset.mem_erase]
    exact ⟨hkj,hki',mem_positiveSupport.mpr hk⟩
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ hji
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hc i hi).1]
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have h1 : u i = u k * exp (log (u i/u k)) := by
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-log (u k/u j)) := by
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have hv : 5 ≤ gaussianM u c (-c j) →
      4 ≤ (positiveSupport u).card ∧ -c j < 3.75 := by
    intro h5
    by_contra! h
    have hg : 2 ≤ (middleLabels (positiveSupport u) i j).card → 3.75 ≤ -c j := by
      intro htwo
      have hg := grouped_diagonal (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj)
        hji'.symm (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
      simp only [Finset.sum_const,nsmul_eq_mul] at hg
      norm_num at hg
      apply h
      have htn : (2:ℝ) ≤ (middleLabels (positiveSupport u) i j).card := by exact_mod_cast htwo
      exact_mod_cast (show (4:ℝ) ≤ (positiveSupport u).card by linarith only [htn,hg])
    have hsum : -c k + (c k-c j) = -c j := by ring
    exact hs.d16_edge_exclusion hal (by linarith)
      (fun l hl => (hc l (mem_positiveSupport.mp hl)).2) hT
      (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj) (Finset.card_pos.mpr ⟨k,hmid⟩)
      hk (log_pos ((one_lt_div hk).mpr hki)) (log_pos ((one_lt_div hj).mpr hjk))
      (show 0 < -c k by linarith only [htop,hs.ordered ha hk hki])
      (sub_pos.mpr (hs.ordered ha hj hjk)) htop (by rw [neg_neg];exact (hc k hk).2.symm)
      (by rw [hsum,neg_neg]) h1 h2 h3 (by rw [hsum];exact h5) (by rw [hsum];exact hg) hdia
  refine ⟨?_,hv⟩
  by_contra! hh
  linarith only [(hv (by linarith only [hh,hs.half_gap (-c j)])).2,hh]

end Selection