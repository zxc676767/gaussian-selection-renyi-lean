import Run18GapSystem

/-! A lossless comparison on any order interval. Endpoint barriers
may use coefficients of either sign. -/
noncomputable section
open Real Set
namespace Selection

variable {a b c r t s M x y : ℝ} {K : ℝ → ℝ}

def Arc18Transfer (a b c r s t : ℝ) (K : ℝ → ℝ) :=
  ∀ P Q : ℝ, P*(a^r-b^r)+Q*(b^r-c^r) < K r →
    P*(a^s-b^s)+Q*(b^s-c^s) < K s → P*(a^t-b^t)+Q*(b^t-c^t) < K t

theorem arc18_strict (hc : 0 < c) (hb : c < b) (ha : b < a) (ha' : a ≤ 1)
    (hr : 0 < r) (ht : r < t) (hs : t < s) (hK : Arc18Transfer a b c r s t K)
    (hM : 0 < M) (h1 : M ≤ K r) (h2 : M ≤ K s) : M < K t := by
  obtain ⟨p,q,hp,he,hf⟩ := arc18_gaps hc hb ha ha' hr ht hs
  let L := M/(p+q)
  have hv : 0 < p+q := zero_lt_one.trans hp
  have hl : L < M := (div_lt_iff₀ hv).mpr (by nlinarith only [mul_pos hM (sub_pos.mpr hp)])
  obtain ⟨P,Q,hP,hQ⟩ := arc18_solve (arc18_det hc hb ha hr (ht.trans hs)) L L
  have hh := hK P Q (hP.trans_lt (hl.trans_le h1)) (hQ.trans_lt (hl.trans_le h2))
  have eq : P*(a^t-b^t)+Q*(b^t-c^t) = M := by
    rw [←he,←hf]
    calc
      _ = (p+q)*L := by linear_combination p*hP + q*hQ
      _ = M := mul_div_cancel₀ M hv.ne'
  exact eq.symm.trans_lt hh

theorem arc18_kernel (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s)
    (hM : 0 < M) (h1 : M ≤ d16Kernel x y r) (h2 : M ≤ d16Kernel x y s) :
    M < d16Kernel x y t := by
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  refine arc18_strict hc hb ha (d17_top_mass hx hy).2 hr ht.1 ht.2
    (K := d16Kernel x y) ?_ hM h1 h2
  exact fun _ _ => d17_kernel_barrier hx hy hr hs (Ioo_subset_Icc_self ht)

theorem arc18_interval (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : s ≤ 1)
    (ht : t ∈ Icc r s) (hM : 0 ≤ M)
    (h1 : M < d16Kernel x y r) (h2 : M < d16Kernel x y s) :
    M < d16Kernel x y t := by
  rcases ht.1.eq_or_lt with h|h
  · rwa [←h]
  rcases ht.2.eq_or_lt with h'|h'
  · rwa [h']
  have he := lt_min h1 h2
  exact he.trans (arc18_kernel hx hy hr hs ⟨h,h'⟩ (hM.trans_lt he)
    (min_le_left _ _) (min_le_right _ _))

end Selection

