import Ties15Factor
import Disk12Hessian

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

def ties15X : Form15 := ContinuousLinearMap.fst ℂ ℂ ℂ
def ties15Y : Form15 := ContinuousLinearMap.snd ℂ ℂ ℂ
def ties15Z : Form15 := ties15X + ties15Y

def split15X : Space15 := (1,-1/2)
def split15Y : Space15 := (-1/2,1)
def split15Z : Space15 := (1/2,1/2)

theorem ties15_triple {U : Set Space15} {f : Space15 → ℂ} (ho : IsOpen U)
    (hf : Regular15 U f) (hx : Vanish15 U ties15X split15X f 3)
    (hy : Vanish15 U ties15Y split15Y f 3) (hz : Vanish15 U ties15Z split15Z f 3) :
    ∃ F, Regular15 U F ∧ ∀ p ∈ U, disk12W p.1 p.2 ^ 3 * F p = f p := by
  obtain ⟨a,ha,ea⟩ := hx.divide ho (by rfl) hf (w := (0,1)) (by simp) rfl
  have cx : ContinuousOn (fun p : Space15 => ties15X p ^ 3) U :=
    ties15X.continuous.continuousOn.pow 3
  have cy : ContinuousOn (fun p : Space15 => ties15Y p ^ 3) U :=
    ties15Y.continuous.continuousOn.pow 3
  have hg : Vanish15 U ties15Y split15Y a 3 := by
    refine hy.remove ho cx ?_ ea
    intro p _ hn h
    exact pow_ne_zero 3 (fun e => hn (Prod.ext e h))
  obtain ⟨b,hb,eb⟩ := hg.divide ho (by rfl) ha (w := (1,0)) (by simp) rfl
  have hc : Vanish15 U ties15Z split15Z a 3 := by
    refine hz.remove ho cx ?_ ea
    intro p _ hn h
    change p.1 + p.2 = 0 at h
    apply pow_ne_zero
    intro e
    change p.1 = 0 at e
    rw [e,zero_add] at h
    exact hn (Prod.ext e h)
  have hd : Vanish15 U ties15Z split15Z b 3 := by
    refine hc.remove ho cy ?_ eb
    intro p _ hn h
    change p.1 + p.2 = 0 at h
    apply pow_ne_zero
    intro e
    change p.2 = 0 at e
    rw [e,add_zero] at h
    exact hn (Prod.ext h e)
  have e1 : ties15Z split15Z = 1 := by change (1:ℂ)/2+1/2 = 1; norm_num
  have e2 : ties15Z (1,-1) = 0 := add_neg_cancel 1
  obtain ⟨F,hF,eF⟩ := hd.divide ho e1 hb (by simp : (1,-1) ≠ (0:Space15)) e2
  refine ⟨F,hF,fun p hp => ?_⟩
  rw [←ea p hp,←eb p hp,←eF p hp]
  change (p.1*p.2*(p.1+p.2))^3 * F p = p.1^3*(p.2^3*((p.1+p.2)^3*F p))
  ring

end Selection
