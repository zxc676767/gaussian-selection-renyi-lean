import Box8Failure
import Gap8Cent

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ}

def Box8Interior (u c : Fin n → ℝ) (α : ℝ) :=
  let M := gaussianM u c
  ∃ j, 0 < u j ∧ ∃ t ∈ Ioo 0 (-c j),
    regMargin M (α-1) t ≤ 0 ∧ 4*(α-1)^2*(M t)^3 ≤ 29 ∧
    M t < 2000000 ∧ t < 4000000 ∧ (M t < 5 ∨ M t-t < 5/4)

theorem PriceSolution.box8_interior (hs : PriceSolution α h u c)
    (ha : 1 < α)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    1/10^9 < α-1 ∧ gaussianM u c 0 < 130 ∧
    (α-1 ≤ 1/100 → NearMinimumShape u ∧ Box8Interior u c α) := by
  have hb : 1/10^9 < α-1 := lt_of_not_ge fun h0 => not_lt_of_ge (hs.unif8_two ha h0 hmin) h3
  refine ⟨hb,?_⟩
  by_cases hr : α-1 ≤ 1/100
  · obtain ⟨j,hj,t,ht,hf,_⟩ := hs.gap8_cent_min_obstruction ha hr hmin h3
    obtain ⟨hc,hs1,hs2,hd,h0⟩ := hs.box8_failure hb ht.1.le hf
    exact ⟨h0,fun _ => ⟨hs.gap8_cent_min_shape ha (Or.inl hr) hmin,
      j,hj,t,ht,hf,hc,hs1,hs2,hd⟩⟩
  refine ⟨?_,fun h => False.elim (hr h)⟩
  by_contra! h0
  refine (not_lt_of_ge (show (positiveMasses u).card ≤ 2 from ?_)) h3
  obtain ⟨_,_,_,hv⟩ := hs.price
  apply hs.two_of_unequal_secants ha
  intro i j k hk hkj hji _ _
  have hc := hs.triple_score_cut ha hk hkj hji
  have hl : 0 ≤ -c i := neg_nonneg.mpr (hv i ((hk.trans hkj).trans hji)).1
  have hx := h0.trans ((gaussianM_increasing hs.law c).monotone hl)
  have hb' : 1/100 ≤ α-1 := le_of_not_ge hr
  have hq := mul_le_mul hb' (pow_le_pow_left₀ (by norm_num) hx 2) (by norm_num) (sub_pos.mpr ha).le
  exact (not_lt_of_ge ((by norm_num : (1:ℝ) ≤ 1/100*130^2).trans hq))
    (hc.trans_le (sub_le_self _ (by positivity)))

theorem gaussian_box8_two (ha : 1 < α) (hu : Law u) (he : entropy α u = h)
    (hh : α*(1-log (normalLoss 130)) ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨c,hs⟩ := min_solution ha hu he hm
  refine (not_lt_of_ge (hs.gap8_entropy_score ha hh)) (hs.box8_interior ha ?_ h3).2.1
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
