import Triad11Fine
import Triad11Compact

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

theorem triad11_recenter {x y m : ℝ} (hm : m = (2*x+y)/3) :
    triad11Integral x y = fun z => triad11Sym m (m-x) (m-(x+y)) (m+z) := by
  subst m
  funext z
  let a := (2*x+y)/3
  change triad11Integral x y z = triad11Sym a (a-x) (a-(x+y)) (a+z)
  unfold triad11Sym gaussianJ triad11Integral
  conv_rhs => rw [← integral_add_right_eq_self _ a]
  apply integral_congr_ae
  filter_upwards with t
  rw [triad11_product,add_sub_cancel_right,
    show t+a-(a-x) = t+x by ring,show t+a-(a-(x+y)) = t+(x+y) by ring,
    show t+a-(a+z) = t-z by ring]
  ring

theorem triad11_good_translate {J : ℝ → ℝ} {t m : ℝ}
    (h : Triad11Good J (t-m)) : Triad11Good (fun z => J (m+z)) t := by
  have hD (F : ℝ → ℝ) : deriv (fun z => F (m+z)) = fun z => deriv F (m+z) :=
    funext (deriv_comp_const_add F m)
  simpa only [Triad11Good,triad11Q,triad11R,triad11U,triad11V,triad11Jet,
    triad11J5,triad11J4,triad11J3,hD,show -(t-m) = m+ -t by ring] using h

theorem triad11_inner_good {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ 0.006)
    (ht : t ∈ Icc (0:ℝ) (x+y)) : Triad11Good (triad11Integral x y) t := by
  let m := (2*x+y)/3
  have h0 : m+(m-x)+(m-(x+y)) = 0 := by unfold m;ring
  have h1 : m^2+(m-x)^2+(m-(x+y))^2 ≤ 0.000024 := by
    unfold m
    linarith only [pow_le_pow_left₀ (add_nonneg hx hy) hl 2,mul_nonneg hx hy]
  have h2 : |t-m| ≤ 0.004 := by
    unfold m
    rw [abs_le]
    constructor <;> linarith only [hx,hy,hl,ht.1,ht.2]
  rw [triad11_recenter (m := m) rfl]
  exact triad11_good_translate (triad11_good h0 h1 h2)

theorem triad11_inner {x y β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x+y ≤ 0.006) :
    ¬Triad11Points β (triad11Integral x y) (x+y) :=
  triad11_good_exclude (fun _ h => triad11_inner_good hx hy hl h)

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

omit [NeZero n] in
theorem PriceSolution.triad11_narrow (hs : PriceSolution α h u c)
    (ha : 1 < α) (hn : (positiveSupport u).card = 3)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (h0 : c i = 0) (ht : Triad11Points (α-1) (gaussianJ u c) (-c j)) :
    0.006 < -c j := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have h1 := hs.ordered ha hk hki
  have h2 := hs.ordered ha hj hjk
  rw [triad11_integral hn hi hk hj h0 h1 h2] at ht
  have he : -c k+(c k-c j) = -c j := by ring
  rw [← he] at ht
  by_contra! h
  exact triad11_inner (by linarith only [h0,h1]) (sub_nonneg.mpr h2.le) (he.trans_le h) ht

theorem gaussian_triad11_narrow (hc : Sharp10Matched)
    (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    α < triadOrder-4.5/10^14 ∧ h < log 3-0.00000036 := by
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,_,ht⟩ := gaussian_triad11_points ha hp he hm h3
  have hn := (hs.inter11_regular_triad ha hu hj hjk hki hmid hm).2.1
  have h0 := (hs.triad11_tilt ha hj hjk hki hmid hm).1
  have hg := hs.triad11_narrow ha hn hj hjk hki h0 ht
  have hh := hs.triad11_entropy_cap hp hn ha he (by norm_num) (by norm_num) hj hg
  refine ⟨?_,by linarith only [hh]⟩
  rcases le_or_gt (123/100) α with h|h
  · have hw := hs.triad11_rigidity hc h hn hj hjk hki
    rw [h0,zero_sub] at hw
    linarith only [hw,pow_le_pow_left₀ (by norm_num) hg.le 2]
  linarith only [h,triad_interval.1]

end Selection
