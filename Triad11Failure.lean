import Triad11Rates
import Triad11Dynamics
import Triad11Squeeze
import Triad11Witness

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {x y β Λ p q : ℝ}

def triad11Poly (β d q r s t : ℝ) :=
  (1-β)*(triad11P3 β q r+2*d*triad11P4 β q r s)+d^2*triad11P5 β q r s t

def Triad11Fail (β : ℝ) (J : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ d ∈ Ioo (0:ℝ) 1,
    triad11Poly β d (triad11Q J a) (triad11R J a) (triad11U J a) (triad11V J a) ≤ 0

theorem triad11_unscale {B M Q R U V : ℝ → ℝ} {d S z : ℝ} (hs : 0 < S)
    (hb : 0 < B z) (hm : 0 < M z)
    (hf : (1-β)*(triad11Z3 β S B M Q R z+2*d*triad11Z4 β S B M Q R U z)+
      d^2*triad11Z5 β S B M Q R U V z ≤ 0) :
    triad11Poly β (d/B z) (Q z) (R z) (U z) (V z) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (div_pos hs (mul_pos (pow_pos hb 3) hm))
  apply le_trans _ hf
  unfold triad11Z3 triad11Z4 triad11Z5 triad11Poly triad11Factor
  apply le_of_eq
  field_simp
  ring

theorem triad11_detect {S : ℝ} {M Q R U V : ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hΛ : 0 < Λ)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (hs : 0 < S) (hm : ∀ z, 0 < M z) :
    let B := fun t => Λ*triad11L β Λ t
    (∀ z ∈ Ioo (-x) y, HasDerivAt (triad11Z3 β S B M Q R) (triad11Z4 β S B M Q R U z) z ∧
      HasDerivAt (triad11Z4 β S B M Q R U) (triad11Z5 β S B M Q R U V z) z) →
    Triad11Tilt x y (exp (-((1-β)*p))) (exp ((1-β)*q)) (triad11Z3 β S B M Q R) →
    ∃ z ∈ Ioo (-x) y, ∃ d ∈ Ioo (0:ℝ) 1, triad11Poly β d (Q z) (R z) (U z) (V z) ≤ 0 := by
  intro B h ht
  obtain ⟨z,hz,d,hd,hf⟩ := triad11_squeeze (G := triad11Z3 β S B M Q R)
    (D := triad11Z4 β S B M Q R U) (E := triad11Z5 β S B M Q R U V) hx hy hb hΛ hx' hy'
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2) ht
  have hbz : 0 < B z := mul_pos hΛ (triad11_range hb hΛ hx' hy' (Ioo_subset_Icc_self hz)).1
  exact ⟨z,hz,d/B z,⟨div_pos hd.1 hbz,(div_lt_one hbz).mpr hd.2⟩,
    triad11_unscale (B := B) (M := M) (Q := Q) (R := R) (U := U) (V := V) (z := z)
      (d := d) (β := β) (S := S) hs hbz (hm z) hf⟩

set_option maxHeartbeats 360000 in
theorem triad11_cut (hp : Law u) (hx : 0 < x) (hy : 0 < y) (hb : 0 < β) (hΛ : 0 < Λ)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (hx' : β*x = Λ*(exp (β*p)-1)) (hy' : β*y = Λ*(1-exp (-(β*q))))
    (ht : Triad11Tilt x y (exp (-((1-β)*p))) (exp ((1-β)*q)) (triad11G u c β Λ x)) :
    ∃ a ∈ Icc (0:ℝ) (x+y), Triad11Fail β (gaussianJ u c) a := by
  let J := gaussianJ u c
  let a := triad11AInv u c β Λ x
  let M := gaussianM u c ∘ a
  let Q := triad11Q J ∘ a
  let R := triad11R J ∘ a
  let U := triad11U J ∘ a
  let V := triad11V J ∘ a
  let B := fun t => Λ*triad11L β Λ t
  let S := Λ*gaussianM u c x
  have hb' (z) (hz : z ∈ Ioo (-x) y) : 0 < B z :=
    mul_pos hΛ (triad11_range hb hΛ hx' hy' (Ioo_subset_Icc_self hz)).1
  have hm' (z) : 0 < M z := gaussianM_pos hp c (a z)
  have hB (z) : HasDerivAt B (-β) z := by
    convert (triad11_LD β Λ z).const_mul Λ using 1
    field_simp
    ring
  have h (z) (hz : z ∈ Ioo (-x) y) :
      HasDerivAt (triad11Z3 β S B M Q R) (triad11Z4 β S B M Q R U z) z ∧
      HasDerivAt (triad11Z4 β S B M Q R U) (triad11Z5 β S B M Q R U V z) z := by
    have ha : HasDerivAt a (1/(B z*gaussianM u c (a z))) z :=
      triad11_inverse hp hx hy hb hΛ hl hr hx' hy' (Ioo_subset_Icc_self hz)
    obtain ⟨hM,hQ,hR,hU⟩ := triad11_transport (a := a) (B := B) (z := z) hp c ha
    exact triad11_rates (z := z) (β := β) (B := B) (M := M) (Q := Q) (R := R) (U := U) (V := V) S (hb' z hz) (hm' z) (hB z) hM hQ hR hU
  have eq : triad11G u c β Λ x = triad11Z3 β S B M Q R := triad11_scaled hp c β Λ x hΛ
  rw [eq] at ht
  have hs : 0 < S := mul_pos hΛ (gaussianM_pos hp c x)
  obtain ⟨z,hz,hf⟩ := triad11_detect (M := M) (Q := Q) (R := R) (U := U) (V := V) (S := S)
    hx hy hb hΛ hx' hy' hs hm' h ht
  refine ⟨a z,?_,hf⟩
  have hc : Continuous (logGap (gaussianJ u c)) :=
    continuous_iff_continuousAt.mpr fun z => (gaussianLogGap_deriv hp c z).continuousAt
  have h0 := logGap_zero _ (gaussianJ_pos hp c 0)
  have hT := (triad11_range hb hΛ hx' hy' (Ioo_subset_Icc_self hz)).2
  have hi : triad11T β Λ z + logGap (gaussianJ u c) x ∈
      Icc (logGap (gaussianJ u c) 0) (logGap (gaussianJ u c) (x+y)) :=
    ⟨by linarith only [hT.1,h0,hl],by linarith only [hT.2,hr]⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (add_pos hx hy).le hc.continuousOn hi
  unfold a triad11AInv
  rw [backMap_at hp c x _ v he]
  exact hv

end Selection
