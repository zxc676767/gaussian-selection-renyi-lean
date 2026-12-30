import NearHigh

/-! A parameter test forcing a full simplex face and a fixed curvature
sign up to the last label. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h D T η : ℝ} {i j : Fin n}

structure DenseWindow (n : ℕ) (α h D : ℝ) : Prop where
  order : 1 < α
  dim : 1 < n
  span : 0 < D
  scale : (α-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10
  high : nearThreshold n α D ≤ h

theorem DenseWindow.atom (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h)
    (i : Fin n) : exp (-D) ≤ p i := by
  by_contra! hj
  exact (not_lt_of_ge (hw.high.trans_eq he.symm)) (near_delete hp hw.order hw.span hj hw.dim)

theorem DenseWindow.full (hw : DenseWindow n α h D) (hp : Law p) (he : entropy α p = h)
    (i : Fin n) : 0 < p i :=
  (exp_pos _).trans_le (hw.atom hp he i)

theorem DenseWindow.curve (hw : DenseWindow n α h D) (hs : PriceSolution α h p c)
    (i : Fin n) {t : ℝ} (ht : t ∈ Ioo 0 (-c i)) :
    (α-1)*(gaussianM p c t)^2 < deriv (gaussianM p c) t := by
  have hb := sub_pos.mpr hw.order
  have hw' := profile_square_growth hs.law ht.1 (show (0:ℝ) < 1 by norm_num)
    (fun s _ => gaussianM_deriv_lt_one hs.law c s)
  have hmo : StrictMono (logGap (gaussianJ p c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := hmo ht.2
  have hpos : (0:ℝ) < (positiveSupport p).card := Nat.cast_pos.mpr (support_pos hs.law)
  have hn : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
  have hl := log_le_log (show 0 < 2*((positiveSupport p).card:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : ((positiveSupport p).card:ℝ) ≤ n)
      (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨l,hp0,hl0⟩ := hs.top
  have hP : p l = gaussianJ p c 0 := by rw [← hl0]; exact hs.mass l hp0
  have hi := hw.full hs.law hs.level i
  have hi' := log_le_log (exp_pos _) (hw.atom hs.law hs.level i)
  rw [log_exp] at hi'
  have he : logGap (gaussianJ p c) (-c i) ≤ D := by
    rw [logGap,neg_neg,← hP,← hs.mass i hi,log_div hp0.ne' hi.ne']
    linarith only [hi',log_nonpos hp0.le (law_le_one hs.law l)]
  refine lt_of_lt_of_le ?_ (hs.near_curvature ht.1.le)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (by linarith only [hs.near_endpoint,hl,hg,he,hw']) hb) hw.scale

theorem DenseWindow.top (hw : DenseWindow n α h D) (hs : PriceSolution α h p c)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hij : p i < p j) : p j = gaussianJ p c 0 := by
  have hpos := hw.full hs.law hs.level
  have hj := (hf.stationary j (hpos j)).2.1
  by_contra he
  have hj' := hj.lt_of_ne he
  have hx := priceGap_pos hf.order hf.mult (hpos j) hj'
  have hxy := priceGap_strict hf.order hf.mult (gaussianJ p c 0) (hpos i) hij
  have hsec := ((hf.stationary j (hpos j)).secant hf.order hf.mult hj').trans
    ((hf.stationary i (hpos i)).secant hf.order hf.mult (hij.trans hj')).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun s _ => gaussianLogGap_deriv hs.law c s) hx hxy hsec
  have ht0 := hx.trans ht.1
  have hti := ht.2.trans_eq (hf.price_diff (hpos i))
  let K := logGap (gaussianJ p c)
  let M := gaussianM p c
  have hd (s : ℝ) := secantNumerator_hasDeriv (c := deriv M)
    (gaussianLogGap_deriv hs.law c s) (((gaussianM_smooth hs.law c).1 s).hasDerivAt) (α-1)
  have hm : StrictMonoOn (secantNumerator K M (α-1)) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hst
    rw [(hd s).deriv]
    exact mul_pos (mul_pos (mul_pos hf.order hst.1) (exp_pos _))
      (sub_pos.mpr (hw.curve hs i ⟨hst.1,hst.2.trans hti⟩))
  have h := hm (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0
  have hzero : secantNumerator K M (α-1) 0 = 0 := by
    simp [secantNumerator,K,logGap_zero _ (hf.pos _)]
  exact h.ne (hzero.trans hz.symm)

end Selection
