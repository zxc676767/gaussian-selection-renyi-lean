import Triad11Orbit
import NearMoments

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

def triad11Sym (a b c : ℝ) := gaussianJ (nearUniform 3) ![a,b,c]

theorem triad11_product (a b c t : ℝ) :
    gaussianK (nearUniform 3) ![a,b,c] t =
      gaussianPhi (t-a) * gaussianPhi (t-b) * gaussianPhi (t-c) := by
  have hs : positiveSupport (nearUniform 3) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i => mem_positiveSupport.mpr (nearUniform_pos (by decide) i)
  rw [gaussianK,hs,Fin.prod_univ_three]
  rfl

theorem triad11_sym_cyclic (a b c : ℝ) :
    triad11Sym a b c = triad11Sym b c a := by
  have h : gaussianK (nearUniform 3) ![a,b,c] = gaussianK (nearUniform 3) ![b,c,a] := by
    funext t
    rw [triad11_product,triad11_product]
    ring
  unfold triad11Sym gaussianJ
  rw [h]

theorem triad11_phi_tangents (z a : ℝ) :
    log (gaussianPhi z)-a*gaussianOmega z-a^2/2 ≤ log (gaussianPhi (z-a)) ∧
    log (gaussianPhi (z-a)) ≤ log (gaussianPhi z)-a*gaussianOmega z := by
  let F := fun r => log (gaussianPhi r)
  let G := fun r => F r+r^2/2
  have hf (s : ℝ) : HasDerivAt F (gaussianOmega s) s :=
    (gaussianPhi_deriv s).log (gaussianPhi_pos s).ne'
  have hg (s : ℝ) : HasDerivAt G (millsL s) s := by
    convert (hf s).add (((hasDerivAt_id' s).pow 2).div_const 2) using 1
    unfold millsL
    ring
  have hl : StrictMono millsL := strictMono_of_deriv_pos (fun t => by
    rw [(millsL_deriv t).deriv]; exact millsV_pos t)
  rcases lt_trichotomy (z-a) z with ha|ha|ha
  · obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope G millsL ha
      (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
    obtain ⟨v,hv,d⟩ := exists_hasDerivAt_eq_slope F gaussianOmega ha
      (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
    have h1 := (div_lt_iff₀ (sub_pos.mpr ha)).mp (e.symm.trans_lt (hl hu.2))
    have h2 := (lt_div_iff₀ (sub_pos.mpr ha)).mp ((gaussianOmega_strictAnti hv.2).trans_eq d)
    unfold G F millsL at h1
    unfold F at h2
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  · simp [show a = 0 by linarith only [ha]]
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope G millsL ha
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
  obtain ⟨v,hv,d⟩ := exists_hasDerivAt_eq_slope F gaussianOmega ha
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
  have h1 := (lt_div_iff₀ (sub_pos.mpr ha)).mp ((hl hu.1).trans_eq e)
  have h2 := (div_lt_iff₀ (sub_pos.mpr ha)).mp (d.symm.trans_lt (gaussianOmega_strictAnti hv.1))
  unfold G F millsL at h1
  unfold F at h2
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

theorem triad11_jensen {a b c : ℝ} (h : a+b+c = 0) (t : ℝ) :
    let P := gaussianK (nearUniform 3) 0 t
    gaussianK (nearUniform 3) ![a,b,c] t ∈ Icc (triad11Scale a b c * P) P := by
  let p := nearUniform 3
  intro P
  have e : P = gaussianPhi t * gaussianPhi t * gaussianPhi t := by
    have hs : positiveSupport p = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i => mem_positiveSupport.mpr (nearUniform_pos (by decide) i)
    unfold p at hs
    unfold P
    simp only [gaussianK,hs,Fin.prod_univ_three,Pi.zero_apply,sub_zero]
  have ha := triad11_phi_tangents t a
  have hb := triad11_phi_tangents t b
  have hc := triad11_phi_tangents t c
  have hp := long_K_pos (nearUniform 3) ![a,b,c] t
  have hp' : 0 < P := long_K_pos _ _ _
  have hm : 0 < triad11Scale a b c := exp_pos _
  have he : (a+b+c)*gaussianOmega t = 0 := by rw [h,zero_mul]
  rw [mem_Icc,← log_le_log_iff (mul_pos hm hp') hp,← log_le_log_iff hp hp',
    log_mul hm.ne' hp'.ne',triad11Scale,log_exp,e,triad11_product,
    log_mul (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).ne' (gaussianPhi_pos _).ne',
    log_mul (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne',
    log_mul (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).ne' (gaussianPhi_pos _).ne',
    log_mul (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne']
  exact ⟨by linarith only [he,ha.1,hb.1,hc.1],by linarith only [he,ha.2,hb.2,hc.2]⟩

end Selection
