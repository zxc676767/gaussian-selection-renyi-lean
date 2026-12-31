import Anchor11Tail
import Anchor11Upper
import Anchor11Angle

/-! An unconditional lower mass bound and a narrow open entropy strip for long tails. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b c α h : ℝ}

theorem anchor11_exp_seven : exp 7 < 1100 := by
  rw [show (7:ℝ) = (↑(7:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 7) (by norm_num)

theorem anchor11_short_mass (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (hs : a+b+c = 1) (hp : log (a/b) < 2) (hq : log (b/c) < 21/4) :
    0.0005 < c := by
  have hb := hc.trans hcb
  have he : exp 2 < 8 := by
    rw [show (2:ℝ) = (↑(2:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2) (by norm_num)
  have h1 := (exp_lt_exp.mpr hp).trans he
  have h2 := (exp_lt_exp.mpr hq).trans anchor11_exp192
  rw [exp_log (div_pos (hb.trans hba) hb),div_lt_iff₀ hb] at h1
  rw [exp_log (div_pos hb hc),div_lt_iff₀ hc] at h2
  linarith only [h1,h2,hs]

theorem anchor11_long_mass (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (hs : a+b+c = 1) (hq : 21/4 ≤ log (b/c)) (h7 : log (b/c) < 7)
    (hg : (exp (log (a/b))-1)^2 * exp (log (b/c)) < 11.7) :
    0.0004 < c ∧ a < 1.25*b := by
  have hb := hc.trans hcb
  have h1 := anchor11_exp189.trans (exp_le_exp.mpr hq)
  have h2 := (exp_lt_exp.mpr h7).trans anchor11_exp_seven
  have h3 : exp (log (a/b)) < 1.25 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.25)
      (show 0.25 ≤ exp (log (a/b))-1 by linarith only [h]) 2
    linarith only [hg,mul_le_mul hh h1 (by norm_num) (sq_nonneg _)]
  rw [exp_log (div_pos (hb.trans hba) hb),div_lt_iff₀ hb] at h3
  rw [exp_log (div_pos hb hc),le_div_iff₀ hc] at h1
  rw [exp_log (div_pos hb hc),div_lt_iff₀ hc] at h2
  exact ⟨by linarith only [h1,h2,h3,hs],h3⟩

variable {n : ℕ} [NeZero n] {u : Fin n → ℝ} {i j k : Fin n}

/-- One simultaneous window. Every ordered triple of distinct positive masses
must satisfy all the bounds, independently of the number of zero entries. -/
theorem gaussian_anchor11_range (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u)
    (h3 : 2 < (positiveMasses u).card)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) :
    log (u k/u j) < 7 ∧ 0.0004 < u j ∧
      (log (u k/u j) < 21/4 ∧ 0.0005 < u j ∨
        h ∈ Ioo (log 2 + 0.000004) (log 2 + 0.017) ∧ u i < 1.25*u k) := by
  obtain ⟨_,_,_,hN,_⟩ := gaussian_cone11_window ha hu hp he hm h3
  have hS := anchor11_support hj hjk hki hN
  have hmid (l) (hl : 0 < u l) (hli : l ≠ i) (hlj : l ≠ j) : u l = u k := by
    have hs := mem_positiveSupport.mpr hl
    rw [hS] at hs
    simp only [Finset.mem_insert,Finset.mem_singleton,hli,hlj,false_or,or_false] at hs
    exact congrArg u hs
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hkj : k ≠ j := fun e => hjk.ne (congrArg u e.symm)
  have hn := sum_positiveSupport hp
  rw [hS,Finset.sum_insert (by simp [hik,hij]),Finset.sum_insert (by simp [hkj]),
    Finset.sum_singleton,←add_assoc] at hn
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hm
  have h7 := hs.anchor11_long ha hu hj hjk hki hmid hm
  refine ⟨h7,?_⟩
  rcases lt_or_ge (log (u k/u j)) (21/4) with hq|hq
  · have h2 := (hs.inter11_regular_triad ha hu hj hjk hki hmid hm).2.2.1
    have hc := anchor11_short_mass hj hjk hki hn h2 hq
    exact ⟨lt_trans (by norm_num) hc,Or.inl ⟨hq,hc⟩⟩
  obtain ⟨hr,hstat,hch⟩ := hs.anchor11_necessary ha hu hj hjk hki hmid hm
  have hP := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  have hg := anchor11_small_gap (sub_pos.mpr ha) (by linarith only [hu])
    hP hq (by linarith only [h7]) hr hstat hch
  obtain ⟨hc,hab⟩ := anchor11_long_mass hj hjk hki hn hq h7 hg
  have hh := anchor11_entropy ha hu hp hj hjk hki hN hq hg
  exact ⟨hc,Or.inr ⟨⟨by linarith only [hh,hc,he],
    he.symm.trans_lt (anchor11_upper ha hu hp hj hjk hki hN hq)⟩,hab⟩⟩

end Selection
