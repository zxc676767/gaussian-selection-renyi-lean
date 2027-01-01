import Min12Cost
import Min12Det

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def min12X (x y : ℝ) := tri8Weight (x+y) x
def min12Y (x y : ℝ) := tri8Weight x (x+y)
def min12Z (x y : ℝ) := tri8Weight (-y) (-(x+y))

def min12Score (a b c x y d : ℝ) :=
  min12Signal x y (log (a/b)) (log (b/c)) d

def min12Surplus (a b c x y d : ℝ) :=
  min12Numer (min12X x y) (min12Y x y) (min12Z x y) x y -
  min12Loss a b c x y d * min12Det (min12X x y) (min12Y x y) (min12Z x y)

def Min12Necessary (a b c x y β : ℝ) :=
  min12Score a b c x y β = 0 ∧
    ∀ d > (0:ℝ), min12Score a b c x y d ≤ 0 → min12Surplus a b c x y d ≤ 0

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {i j k : Fin n} {α h : ℝ}

set_option maxHeartbeats 1500000 in
theorem PriceSolution.min12_necessary (hs : PriceSolution α h p v)
    (ha : 1 < α) (hu : α ≤ 2) (hn : (positiveSupport p).card = 3)
    (hj : 0 < p j) (hjk : p j < p k) (hki : p k < p i)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    Min12Necessary (p i) (p k) (p j) (v i-v k) (v k-v j) (α-1) := by
  let x := v i-v k
  let y := v k-v j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : p i ≠ p j := (hjk.trans hki).ne'
  have hik : i ≠ k := fun e => hki.ne (congrArg p e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg p e)
  have hx : 0 < x := sub_pos.mpr (hs.ordered ha hk hki)
  have hy : 0 < y := sub_pos.mpr (hs.ordered ha hj hjk)
  obtain ⟨T,η,_,hc⟩ := hs.price
  have hc' := fun l (hl : l ∈ positiveSupport p) => (hc l (mem_positiveSupport.mp hl)).2
  have hx' : x = T*(p i)^(α-1)-T*(p k)^(α-1) := by
    unfold x
    linarith only [(hc i hi).2,(hc k hk).2]
  have hy' : y = T*(p k)^(α-1)-T*(p j)^(α-1) := by
    unfold y
    linarith only [(hc k hk).2,(hc j hj).2]
  have hh := (min12_power_order hki hk hj hx' hy' (sub_pos.mpr ha)).1
  refine ⟨hh,?_⟩
  intro d hd hd'
  have hdβ := min12_signal_order (log_pos ((one_lt_div hk).mpr hki)) hx hy
    (sub_pos.mpr ha) hh hd'
  have hM := min12_loss_mono hki hk hj hx hy hd hdβ (by linarith only [hu])
  rw [min12_loss_eq hki hk hj hx' hy' (sub_pos.mpr ha)] at hM
  have h1 : min12Edge (v i) (v j) (v k) = min12X x y := by
    rw [min12Edge,min12X,show x+y=v i-v j by unfold x y;ring]
  have h2 : min12Edge (v i) (v k) (v j) = min12Y x y := by
    rw [min12Edge,min12Y,show x+y=v i-v j by unfold x y;ring]
  have h3 : min12Edge (v j) (v k) (v i) = min12Z x y := by
    rw [min12Edge,min12Z,show -y=v j-v k by unfold y;ring,
      show -(x+y)=v j-v i by unfold x y;ring]
  have hp := min12_edge_pos (v i) (v j) (v k)
  have hq := min12_edge_pos (v i) (v k) (v j)
  have hr := min12_edge_pos (v j) (v k) (v i)
  have he := min12_schur hp hq hr
    (hs.min12_test ha hn hi hj hk hne hik hjk' hm hc')
  have hz := he.trans (mul_le_mul_of_nonneg_right hM (min12_det_pos hp hq hr).le)
  rw [h1,h2,h3] at hz
  exact sub_nonpos.mpr hz

end Selection
