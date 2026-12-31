import Triad11Trade
import Binary10Ratio

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {β p q r : ℝ}

theorem triad11_small_angle (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hpp : p < 2) (hq : 0 < q) (hr : 0 < r)
    (hstat : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (hch : chordF β q ≤ (1+r)^2) :
    exp p < 4*(1+exp (-q)) := by
  apply triad11_odds hq hpp
  intro hp'
  obtain ⟨h1,hz⟩ := triad11_reduced_r hb hu hp' hq hr hstat hch
  have h2 := triad11_r_lower hb hu hq hr hch hz
  have h3 : 0.965 ≤ (1-9*β/13)*(1+0.675*β) := by
    linarith only [hu,mul_le_mul_of_nonneg_right hu hb.le]
  have h4 : 1+q/4 ≤ (1+(1-β)*q/4)*(1+β*q/2) := by
    linarith only [mul_pos hb hq,mul_nonneg (show 0 ≤ 1-β by linarith only [hu])
      (mul_pos hb (pow_pos hq 2)).le]
  have h5 := mul_le_mul h3 h4 (by positivity) (by linarith only [h3])
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_pos hp hq).le
  have h7 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ p*(1+0.675*β)*(1+β*q/2) by positivity)
  apply le_of_mul_le_mul_right _ hq
  linarith only [h1,h6,h7,hq]

theorem triad11_chord {x y : ℝ} (hb : 0 < β) (hp : 0 < p)
    {m D : ℝ} (hm : 1 ≤ m) (hd : 0 < D)
    (he : (chordF β q + (y/x)^2/chordF β p)*D ≤ (1+y/x)^2*D/m) :
    chordF β q ≤ (1+y/x)^2 := by
  have h1 : 0 < chordF β p :=
    mul_pos (exp_pos _) (by linarith only [chordR_lower (mul_pos hb hp),mul_pos hb hp])
  have h2 := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg (1+y/x)) hd.le)
    zero_lt_one hm
  rw [div_one] at h2
  exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h1.le)).trans
    (le_of_mul_le_mul_right (he.trans h2) hd)

variable {n : ℕ} {u : Fin n → ℝ} {i j k : Fin n}

theorem triad11_mass (hp : Law u)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (h : exp (log (u i/u k)) < 4*(1+exp (-log (u k/u j)))) : u i < 4/5 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg u e)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := u)
    (Finset.subset_univ ({i,j,k} : Finset (Fin n))) (fun l _ _ => hp.1 l)
  rw [hp.2,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk']),
    Finset.sum_singleton] at hsum
  rw [exp_log (div_pos hi hk),exp_neg,exp_log (div_pos hk hj),inv_div,
    div_lt_iff₀ hk,mul_assoc,add_mul,div_mul_cancel₀ _ hk.ne'] at h
  linarith only [hsum,h]

end Selection
