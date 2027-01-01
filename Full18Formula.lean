import Full18Shape
import Cut18Sharp

/-! Recovery of the two masses from the input by a single sublevel integral. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

def full18Head (k l : ℕ) (a h : ℝ) :=
  (k : ℝ)/(k+l) + ∫ z, {z : ℝ | z ∈ Ioo ((k:ℝ)/(k+l)) 1 ∧
    twoPower k l a z < exp ((1-a)*h)}.indicator (fun _ => (1:ℝ)) z

variable {n k l : ℕ} {p : Fin n → ℝ} {a h z : ℝ}

theorem full18_sublevel (hk : 0 < k) (hl : 0 < l) (ha : 1 < a)
    (hz : TwoRoot k l a h z) : full18Head k l a h = z := by
  have he : {t : ℝ | t ∈ Ioo ((k:ℝ)/(k+l)) 1 ∧
      twoPower k l a t < exp ((1-a)*h)} = Ioo ((k:ℝ)/(k+l)) z := by
    ext t
    have hm := twoPower_strict hk hl ha
    have hz' := Ioo_subset_Icc_self hz.1
    constructor
    · rintro ⟨ht,hp⟩
      exact ⟨ht.1,(hm.lt_iff_lt (Ioo_subset_Icc_self ht) hz').mp (hp.trans_eq hz.2.symm)⟩
    intro ht
    have ht' : t ∈ Ioo ((k:ℝ)/(k+l)) 1 := ⟨ht.1,ht.2.trans hz.1.2⟩
    exact ⟨ht',(hm (Ioo_subset_Icc_self ht') hz' ht.2).trans_eq hz.2⟩
  rw [full18Head,he,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (k:ℝ)/(k+l)+(volume (Ioo ((k:ℝ)/(k+l)) z)).toReal * 1 = _
  rw [Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hz.1.1.le),mul_one]
  ring

def full18Law (n : ℕ) (a h : ℝ) (i j : Fin n) :=
  let x := full18Head 1 (n-1) a h
  if j = i then x else (1-x)/(↑(n-1 : ℕ) : ℝ)

theorem full18_model (ha : 1 < a) (hp : Law p) (he : entropy a p = h)
    (ht : TwoPattern p 1 (n-1)) (hn : 1 < n) :
    (1:ℝ)/n < full18Head 1 (n-1) a h ∧ full18Head 1 (n-1) a h < 1 ∧
    ∃ i, p = full18Law n a h i := by
  obtain ⟨x,y,ht⟩ := ht
  have hl : 0 < n-1 := by omega
  obtain ⟨z,hz,hx,hy⟩ := ht.root (by decide) hl ha hp he
  have hh := full18_sublevel (by decide) hl ha hz
  have hn' : (1:ℝ) + ↑(n-1 : ℕ) = n := by exact_mod_cast (show 1+(n-1)=n by omega)
  have hz' := hz.1.1
  rw [Nat.cast_one,hn'] at hz'
  simp only [Nat.cast_one,div_one] at hx
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ht.2.2.1
  rw [hh]
  refine ⟨hz',hz.1.2,i,?_⟩
  have hfull := support_all_iff.mpr (ht.support_card.trans (by omega : 1+(n-1)=n))
  ext j
  rw [full18Law,hh]
  by_cases hij : j = i
  · rw [if_pos hij]
    exact (mem_massClass.mp (show j ∈ massClass p x by simp [hi,hij])).trans hx
  rw [if_neg hij]
  rcases ht.2.2.2.2 j with hj|hj|hj
  · have hm := mem_massClass.mpr hj
    rw [hi,Finset.mem_singleton] at hm
    exact (hij hm).elim
  · exact hj.trans hy
  exact ((hfull j).ne' hj).elim

end Selection
