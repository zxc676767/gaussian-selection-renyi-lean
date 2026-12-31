import Anchor11Six
import Anchor11Range
import Anchor11Exact

/-! Joint compactness and the residual entropy strip. -/
noncomputable section
open Real Set Filter Profiles
open scoped Topology
namespace Selection

/-! From the joint chord bound to a compact triangle for both price gaps. -/
section
variable {p q β x y b : ℝ}

theorem anchor11_exp_four : (54:ℝ) ≤ exp 4 := by
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact (show (54:ℝ) ≤ 2.718^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)

theorem anchor11_exp_mid (hq : 3.5 ≤ q) : 54*(q-3) ≤ exp q := by
  have hh := mul_le_mul anchor11_exp_four (add_one_le_exp (q-4))
    (by linarith only [hq]) (exp_pos _).le
  rw [←exp_add,show 4+(q-4)=q by ring] at hh
  linarith only [hh]

theorem anchor11_exp_small (hq : 2.5 ≤ q) : 20*(q-2) ≤ exp q := by
  have he : (20:ℝ) ≤ exp 3 := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact (show (20:ℝ) ≤ 2.718^3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have hh := mul_le_mul he (add_one_le_exp (q-3))
    (by linarith only [hq]) (exp_pos _).le
  rw [←exp_add,show 3+(q-3)=q by ring] at hh
  linarith only [hh]

theorem anchor11_small_total (hu : β ≤ 1/4) (hp : 0 < p) (h2 : p < 2)
    (h4 : q ≤ 4) (hc : p*(exp q-exp (β*q)) ≤ 2*q+1.1*q^2) : p+q < 4.5 := by
  rcases le_total q 2.5 with hq|hq
  · linarith only [hq,h2]
  have hz : exp (β*q) ≤ 2.75 := by
    have hh : β*q ≤ 1 := by
      linarith only [h4,mul_le_mul_of_nonneg_right hu (by linarith only [hq] : 0 ≤ q)]
    linarith only [exp_le_exp.mpr hh,exp_one_lt_d9]
  by_contra! hh
  have hh' : 4.5-q ≤ p := by linarith only [hh]
  rcases le_total q 3.5 with h|h
  · have ht := mul_le_mul hh' (sub_le_sub (anchor11_exp_small hq) hz)
      (by linarith only [hq]) hp.le
    linarith only [hc,ht,hq,h,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]
  have ht := mul_le_mul hh' (sub_le_sub (anchor11_exp_mid h) hz)
    (by linarith only [h]) hp.le
  linarith only [hc,ht,h4,h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h4)]

theorem anchor11_wide (hu : β ≤ 1/4) (hp : 0 < p)
    (h4 : 4 ≤ q) (h6 : q ≤ 6) (hc : p*(exp q-exp (β*q)) ≤ 2*q+1.1*q^2) : p < 0.6 := by
  have hz := (exp_le_exp.mpr (show β*q ≤ 9/4 by
    linarith only [mul_le_mul hu h6 (by linarith only [h4] : 0 ≤ q) (by norm_num)])).trans
      anchor11_exp9.le
  by_contra! hh
  have ht := mul_le_mul hh (sub_le_sub (anchor11_exp_mid (by linarith only [h4] : 3.5 ≤ q)) hz)
    (by linarith only [h4]) hp.le
  linarith only [hc,ht,h4,h6,mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h6)]

theorem anchor11_bridge (hp : 0 < p) (hp' : p < 0.6)
    (hb : 0 < b) (hq : 0 < q) (h6 : q < 6)
    (hn : b*exp p+b+b*exp (-q)=1) (hx : 9/8*x ≤ p)
    (hc : b*exp (-q) ≤ 0.0504*exp (6.561-1.5*x-3*y)) : x+y < 4 := by
  have he := inter11_exp_upper hp.le (by linarith only [hp'])
  have hh : exp p ≤ 2 := by
    have h1 : exp p-1 ≤ 1 := he.trans
      ((div_le_iff₀ (by linarith only [hp'])).mpr (by linarith only [hp']))
    linarith only [h1]
  have ht : 1/4 ≤ b := by
    linarith only [hn,mul_le_mul_of_nonneg_left hh hb.le,mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (neg_nonpos.mpr hq.le)) hb.le]
  have hr : 0.0504*exp 1.5 ≤ b := by
    have h1 : exp 0.5 ≤ 1.67 := by
      linarith only [inter11_exp_upper (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num)]
    have h2 := mul_le_mul exp_one_lt_d9.le h1 (exp_pos _).le (by norm_num)
    rw [←exp_add,show (1:ℝ)+0.5=1.5 by norm_num] at h2
    linarith only [ht,h2]
  have hh' := (mul_le_mul_of_nonneg_right hr (exp_pos (-q)).le).trans hc
  rw [mul_assoc,←exp_add] at hh'
  have hh'' := exp_le_exp.mp (le_of_mul_le_mul_left hh' (by norm_num))
  linarith only [hh'',h6,hx,hp']
end

/-! The residual three-point domain on any finite positive face. -/
section
variable {p q b : ℝ}

theorem anchor11_mass_floor (hb : 0 < b) (hp : 0 < p)
    (hn : b*exp p+b+b*exp (-q)=1) (h6 : q < 6)
    (hs : q ≤ 4 → p+q < 4.5) (hl : 4 ≤ q → p < 0.6)
    (ht : 21/4 ≤ q → b*exp p < 1.25*b) :
    0.001 < b*exp (-q) := by
  have h1 := congrArg (fun t : ℝ => t*exp q) hn
  dsimp only at h1
  rw [add_mul,add_mul,mul_assoc b,mul_assoc b,←exp_add,←exp_add,
    neg_add_cancel,exp_zero,mul_one,one_mul] at h1
  have h2 : exp (p+q)+exp q+1 < 1000 := by
    rcases le_total q 4 with h|h
    · have he : exp 6 < 405 := by
        rw [show (6:ℝ) = (↑(6:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
        exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 6) (by norm_num)
      linarith only [(exp_lt_exp.mpr ((hs h).trans (by norm_num : (4.5:ℝ) < 6))).trans he,
        (exp_lt_exp.mpr h6).trans he]
    rw [exp_add]
    rcases le_total q (21/4) with hs'|hs'
    · have hq := (exp_le_exp.mpr hs').trans anchor11_exp192.le
      have he := inter11_exp_upper hp.le ((hl h).trans (by norm_num))
      rw [le_div_iff₀ (show 0 < 1-p/2 by linarith only [hl h])] at he
      have he' : exp p ≤ 2 := by
        by_contra! hh
        linarith only [he,hl h,mul_lt_mul_of_pos_right hh
          (show 0 < 1-p/2 by linarith only [hl h])]
      linarith only [hq,mul_le_mul_of_nonneg_right he' (exp_pos q).le]
    have hu : exp p < 1.25 := by
      apply lt_of_mul_lt_mul_left _ hb.le
      linarith only [ht hs']
    have he : exp 6 < 405 := by
      rw [show (6:ℝ) = (↑(6:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 6) (by norm_num)
    have hq := (exp_lt_exp.mpr h6).trans he
    linarith only [hq,mul_le_mul_of_nonneg_right hu.le (exp_pos q).le]
  rw [exp_neg,←div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
  linarith only [h1,mul_lt_mul_of_pos_left h2 hb]

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 2200000 in
theorem PriceSolution.anchor11_domain (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth (full10Face α h u) u) :
    -c j < 4 ∧ log (u k/u j) < 6 ∧ 0.001 < u j ∧
    (21/4 ≤ log (u k/u j) →
      h ∈ Ioo (log 2 + 0.00001) (log 2 + 0.017) ∧ u i < 1.25*u k) := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg u e)
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨_,hwin⟩ := hs.inter11_regular_triad ha hu hj hjk hki hm hmin
  have hN := hwin.1
  have h6 : q < 6 := hs.anchor11_six ha hu hj hjk hki hm hmin
  obtain ⟨htop,hx,hy,_,hp0,_,hys,_⟩ :=
    hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  change 0 < x at hx
  change 0 < y at hy
  change 9/8*x ≤ p at hp0
  change y*gaussianM u c x ≤ q at hys
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have hn := sum_positiveSupport hs.law
  rw [anchor11_support hj hjk hki hN,Finset.sum_insert (by simp [hne,hik]),
    Finset.sum_insert (by simp [hjk'.symm]),Finset.sum_singleton,←add_assoc] at hn
  have hn' := hn
  rw [h1,h3] at hn'
  obtain ⟨hr,hstat,hc⟩ := hs.anchor11_necessary ha hu hj hjk hki hm hmin
  have hb := sub_pos.mpr ha
  have hu' : α-1 ≤ 1/4 := by linarith only [hu]
  have h9 : q ≤ 9 := by linarith only [h6]
  have hc' := anchor11_chord hb hu' hp hq h9 hr hstat hc
  have hsmall (h : q ≤ 4) : p + q < 4.5 := anchor11_small_total hu' hp hwin.2.1 h hc'
  have hbig (h : 4 ≤ q) : p < 0.6 := anchor11_wide hu' hp h h6.le hc'
  have hbot : -c j < 4 := by
    rw [show -c j = x+y by unfold x y;ring]
    rcases le_total q 4 with h|h
    · obtain ⟨_,_,_,hl,_⟩ := hs.triad11_tilt ha hj hjk hki hm hmin
      have hv := (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).2.1
      have hS : 9/8 ≤ gaussianM u c x := le_of_mul_le_mul_right (hp0.trans hv) hx
      have hm' : y*(9/8) ≤ q := (mul_le_mul_of_nonneg_left hS hy.le).trans hys
      apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 9/8)
      calc
        9/8*(x+y) = 9/8*x+y*(9/8) := by ring
        _ ≤ p+q := add_le_add hp0 hm'
        _ < 4.5 := hsmall h
        _ = 9/8*4 := by norm_num
    have hcone := cone11_mass hs.law hi hj hk hne hik hjk'
      (by unfold x y;linarith only [htop] : c i = c j+y+x)
      (by unfold y;ring : c k = c j+y)
    rw [←hs.mass j hj,h3] at hcone
    exact anchor11_bridge hp (hbig h) hk hq h6 hn' hp0 hcone
  have hg := fun h => anchor11_small_gap hb hu' hp h h9 hr hstat hc
  have ht (h : 21/4 ≤ q) : u i < 1.25*u k :=
    (anchor11_long_mass hj hjk hki hn h (h6.trans (by norm_num)) (hg h)).2
  have hmass : 0.001 < u j := by
    rw [h3]
    exact anchor11_mass_floor hk hp hn' h6 hsmall hbig (fun h => h1.symm.trans_lt (ht h))
  refine ⟨hbot,h6,hmass,?_⟩
  intro he
  have hL := anchor11_entropy ha hu hs.law hj hjk hki hN he (hg he)
  exact ⟨⟨by linarith only [hL,hmass,hs.level],
    hs.level.symm.trans_lt (anchor11_upper ha hu hs.law hj hjk hki hN he)⟩,ht he⟩

theorem gaussian_anchor11_domain (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ c, PriceSolution α h u c ∧ ∃ i j k, 0.001 < u j ∧ u j < u k ∧ u k < u i ∧
      -c j < 4 ∧ log (u k/u j) < 6 ∧ (positiveSupport u).card = 3 ∧
      (21/4 ≤ log (u k/u j) →
        h ∈ Ioo (log 2 + 0.00001) (log 2 + 0.017) ∧ u i < 1.25*u k) := by
  obtain ⟨c,hs,i,j,k,hj,hjk,hki,hmid,_⟩ := gaussian_triad11_tilt ha hp he hm h3
  obtain ⟨hb,hq,hc,ht⟩ := hs.anchor11_domain ha hu hj hjk hki hmid hm
  exact ⟨c,hs,i,j,k,hc,hjk,hki,hb,hq,(hs.inter11_regular_triad ha hu hj hjk hki hmid hm).2.1,ht⟩
end


/-- A test in the single scalar parameter, using the point actually compared.
No stationarity or local optimality hypothesis is imposed in this definition. -/
def Anchor11Admissible (α h t : ℝ) : Prop :=
  let d := orbit11Direct 1 1 1 α h t
  let a := orbit11A 1 1 1 t d
  let b := orbit11B 1 1 1 t d
  let z := orbit11C 1 1 1 t d
  let q := log (b/z)
  d < 4 ∧ 0.001 < z ∧ q < 6 ∧
    (h ≤ log 2 → 1/20 < t) ∧
    (21/4 ≤ q → h ∈ Ioo (log 2 + 0.00001) (log 2 + 0.017) ∧ a < 1.25*b)

open SharpGap
variable {n : ℕ} [NeZero n] {α h t : ℝ}

set_option maxHeartbeats 2000000 in
theorem gaussian_anchor11_admissible (S : Orbit11Strip false n 1 1 1 h)
    (ha : 1 < α) (hu : α ≤ 1.25) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : orbit11Track 1 1 1 α h t = orbit11Answer false n α h) :
    Anchor11Admissible α h t := by
  have R := S.winner_root ha (by decide) ht he
  let B := Orbit11Block.canon S.1
  let d := orbit11Radius 1 1 1 α h t
  let p := B.ray t d
  let v := B.offsets t d
  have hs : PriceSolution α h p v := R.priced ha B
  have hpt : orbit11Point α h t S.1 = p := by
    simp only [orbit11Point,if_neg (by decide : (1:ℕ) ≠ 0),
      orbit11_direct_scale R.shape ha (R.scale ha),p,B,d]
  have ho : Orbit11Opt false α h p :=
    (orbit11_opt_iff ha).mpr ⟨_,_,_,S,t,ht,he,Equiv.refl _,hpt.symm⟩
  have hmin : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p := ho.2.2
  have hm : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hmin r ⟨hr.1,hr.2.1⟩
  obtain ⟨hz,hzb,hba⟩ := R.shape.ordered (R.scale ha).1
  have L : Orbit11Levels p 1 1 1 (orbit11A 1 1 1 t d) (orbit11B 1 1 1 t d)
      (orbit11C 1 1 1 t d) := B.levels (by decide) (by decide) hz hzb hba
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨k,hk⟩ := L.exists_b (by decide)
  obtain ⟨j,hj'⟩ := Finset.card_pos.mp ((by decide : 0 < 1).trans_eq B.cardC.symm)
  have hj : p j = orbit11C 1 1 1 t d := B.vecC hj'
  have hv : v j = -d := B.vecC hj'
  have hpj := hz.trans_eq hj.symm
  have hjk := hj.trans_lt (hzb.trans_eq hk.symm)
  have hki := hk.trans_lt (hba.trans_eq hi.symm)
  have hmid (l) (hl : 0 < p l) (hli : l ≠ i) (hlj : l ≠ j) : p l = p k := by
    have hl' := mem_positiveSupport.mpr hl
    rw [anchor11_support hpj hjk hki L.size] at hl'
    simp only [Finset.mem_insert,Finset.mem_singleton,hli,hlj,false_or,or_false] at hl'
    exact congrArg p hl'
  have hd := hs.anchor11_domain ha hu hpj hjk hki hmid hm
  rw [hv,neg_neg,hi,hj,hk] at hd
  unfold Anchor11Admissible
  rw [orbit11_direct_scale R.shape ha (R.scale ha)]
  exact ⟨hd.1,hd.2.2.1,hd.2.1,fun hh => gaussian_anchor11_winner S ha hu hh ht he,
    hd.2.2.2⟩

theorem gaussian_anchor11_loss (S : Orbit11Strip false n 1 1 1 h)
    (ha : 1 < α) (hu : α ≤ 1.25) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : ¬Anchor11Admissible α h t) :
    orbit11Answer false n α h < orbit11Track 1 1 1 α h t := by
  obtain ⟨hp,he,hw⟩ := S.feasible ha ht
  exact lt_of_le_of_ne ((orbit11_min_bound ha hp he).trans_eq hw)
    (fun eq => hx (gaussian_anchor11_admissible S ha hu ht eq.symm))

theorem gaussian_anchor11_screen (ha : 1 < α) (hu : α ≤ 1.25) :
    Orbit11Obstacle α h ↔ h ∈ Ioo 0 (log 3) ∧
      ∃ t ∈ Ioo (0:ℝ) 1, Anchor11Admissible α h t ∧
        orbit11Track 1 1 1 α h t ≤ orbit11End3 α h := by
  have ht' := sweep11_end (α := α) (h := h) ha (fun e => (e.not_le hu).elim)
  constructor
  · intro ho
    have hh := (ht'.mp ho).1
    obtain ⟨_,hp⟩ := sweep11_row ha hu ((sweep11_transfer ha hu).mp ho)
    obtain ⟨S,ht⟩ := (orbit11_pattern_iff ha).mp hp
    obtain ⟨t,hv,hE⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
    refine ⟨hh,t,hv,gaussian_anchor11_admissible S ha hu hv hE,?_⟩
    rw [hE]
    exact (orbit11_three_end hh).mp (orbit11_min_benchmark ha)
  rintro ⟨hh,t,hv,_,ht⟩
  exact ht'.mpr ⟨hh,t,hv,ht⟩

end Selection
