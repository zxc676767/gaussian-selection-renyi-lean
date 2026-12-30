import NearExtremaRegular

/-! Any third level forces an exponentially small positive atom. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h D : ℝ}

theorem PriceSolution.near_tiny (hs : PriceSolution α h p c)
    (ha : 1 < α) (hr : NearExtremaRange α n)
    (hd : (α-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10)
    (h3 : 2 < (positiveMasses p).card) : ∃ j, 0 < p j ∧ p j < exp (-D) := by
  have hn : (positiveSupport p).card ≤ n := by
    simpa using (positiveSupport p).card_le_univ
  have hr' := hr.restrict ha (support_pos hs.law) hn
  have hc : (positiveMasses p).card = 3 := le_antisymm (hs.near_range ha hr') h3
  let f := (positiveMasses p).orderIsoOfFin hc
  obtain ⟨i,hp,hi⟩ := mem_positiveMasses.mp (f 2).2
  obtain ⟨j,hj,hj'⟩ := mem_positiveMasses.mp (f 0).2
  obtain ⟨k,_,hk⟩ := mem_positiveMasses.mp (f 1).2
  have hjk : p j < p k := by rw [hj',hk]; exact f.strictMono (by decide : (0:Fin 3) < 1)
  have hki : p k < p i := by rw [hk,hi]; exact f.strictMono (by decide : (1:Fin 3) < 2)
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hk0 := hj.trans hjk
  have hkt := hki.trans_le (hf.stationary i hp).2.1
  have hgap := priceGap_pos hf.order hf.mult hk0 hkt
  have hp' := priceGap_strict hf.order hf.mult (gaussianJ p c 0) hj hjk
  have he := ((hf.stationary k hk0).secant hf.order hf.mult hkt).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkt)).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hgap hp' he
  have ht0 := hgap.trans ht.1
  have htj := ht.2.trans_eq (hf.price_diff hj)
  have hcur := (hs.near_curvature ht0.le).trans_lt (hs.near_critical ha hr' t ht0 hz)
  have hw := profile_square_growth hs.law ht0 (show (0:ℝ) < 1 by norm_num)
    (fun s _ => gaussianM_deriv_lt_one hs.law c s)
  have hmo : StrictMono (logGap (gaussianJ p c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := hmo htj
  have hpos : (0:ℝ) < (positiveSupport p).card := Nat.cast_pos.mpr (support_pos hs.law)
  have hl := log_le_log (show 0 < 2*((positiveSupport p).card:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : ((positiveSupport p).card:ℝ) ≤ n)
      (by norm_num : (0:ℝ) ≤ 2))
  have hd' : (α-1)*((gaussianM p c 0)^2+2*D) ≤ 1/10 :=
    le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [hs.near_endpoint,hl]) (sub_pos.mpr ha).le) hd
  have hlt : D < logGap (gaussianJ p c) (-c j) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
    linarith only [hd',hcur,mul_lt_mul_of_pos_left hw (sub_pos.mpr ha),
      mul_lt_mul_of_pos_left hg (sub_pos.mpr ha)]
  obtain ⟨l,hp0,hl0⟩ := hs.top
  have hP : p l = gaussianJ p c 0 := by rw [← hl0]; exact hs.mass l hp0
  rw [logGap,neg_neg,← hP,← hs.mass j hj,log_div hp0.ne' hj.ne'] at hlt
  refine ⟨j,hj,?_⟩
  rw [← log_lt_log_iff hj (exp_pos _),log_exp]
  linarith only [hlt,log_nonpos hp0.le (law_le_one hs.law l)]

end Selection
