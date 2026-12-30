import EdgeRate
import EdgeCap
import RepeatSplit

/-! All data used for the remaining endpoint exclusions. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ} {i j : Fin n} {b p q x y : ℝ}

structure EdgeData (u c : Fin n → ℝ) (i j : Fin n) (β p q x y Λ b : ℝ) : Prop where
  law : Law u
  hi : i ∈ positiveSupport u
  hj : j ∈ positiveSupport u
  hne : i ≠ j
  hb : 0 < b
  hp : 0 < p
  hx : 0 < x
  hy : 0 < y
  hq : 10.5 < q
  hβ : 0.1 ≤ β
  hβ' : β ≤ 1/4
  hΛ : 0 < Λ
  hxΛ : β*x = Λ*(exp (β*p)-1)
  hyΛ : β*y = Λ*(1-exp (-(β*q)))
  hl : logGap (gaussianJ u c) x = p
  hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q
  hp0 : 9/8*x ≤ p
  hU : gaussianM u c 0*x ≤ p
  hV : 5 ≤ gaussianM u c (x+y)
  hg : 3.75 ≤ x+y
  hsq : y^2 ≤ 4*q
  hm : 1 ≤ ((middleLabels (positiveSupport u) i j).card : ℝ)
  hsign : (middleLabels (positiveSupport u) i j).card = 1 ∨ 1 ≤ Λ*gaussianM u c x
  hmid : ∀ k ∈ middleLabels (positiveSupport u) i j, c k = -x
  h1 : u i = b*exp p
  h2 : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b
  h3 : u j = b*exp (-q)
  ht : let S := gaussianM u c x
       let U := gaussianM u c 0
       let V := gaussianM u c (x+y)
       let m := ((middleLabels (positiveSupport u) i j).card : ℝ)
       exp ((1-β)*q) * (S*exp (β*q)/V - Λ*S) +
         (y/x)^2*exp (-((1-β)*p)) * (S*exp (β*(-p))/U - Λ*S) ≤
         (1+y/x)^2*(Λ*S-1)/m
  hsplit : (2 ≤ (middleLabels (positiveSupport u) i j).card ∧ q < 20) ∨
    (16 ≤ q ∧ x < 0.1 ∧ (y*gaussianM u c (x+y) ≤ 7*q/3 ∨
      (20 ≤ q ∧ y*gaussianM u c (x+y) ≤ 3*q)))

theorem PriceSolution.edge_data [NeZero n] (hs : PriceSolution α h u c)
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
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    EdgeData u c i j (α-1) p q x y (T*(α-1)*b^(α-1)) b := by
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
  obtain ⟨hlo,hmid,hlarge⟩ := hs.edge_strip hal ha' hc hT hi hj hm hb hp hq hx hy hc0 hc1
    hc2 h1 h2 h3 hM hgap hmin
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
  have ht := hs.tangent_defects ha hmin hc hi hj hne rfl hb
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
    have ht' := hs.repeated_min (k := i) ha (show 0 < u l by rw [hlb];exact hb) hlr
      (hlb.trans hrb.symm) (by rw [hlb,h1];exact lt_mul_of_one_lt_right hb (one_lt_exp_iff.mpr hp))
      hmin hc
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

end Selection
