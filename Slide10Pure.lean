import Cap10Cut
import Slide10Exclude

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Slide10Ray (S : Set ℝ) := S = univ ∨ ∃ a : ℝ, a < 5 ∧ S = Ioi a
def slide10Ray (S : Set ℝ) (C : ℝ) := S.indicator (fun _ => C)

/-- Every global maximizer has power one, including a maximizer with mean exactly five. -/
theorem slide10_pure {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) (hb : Cap10Best x p) :
    ∃ C > (0:ℝ), ∃ S : Set ℝ, Slide10Ray S ∧ p =ᵐ[volume] slide10Ray S C := by
  obtain ⟨k,d,hk,hd⟩ := cap10_affine h hb
  have he : k = 0 := (hk.eq_or_lt.resolve_right (fun ht => slide10_exclude h hb ht hd)).symm
  subst k
  refine ⟨exp d,exp_pos _,{t | cap10Free p t},?_,?_⟩
  · rcases cap10_cut h with hs|⟨a,ha,hf⟩
    · exact Or.inl hs
    exact Or.inr ⟨a,ha.trans_le h.cap,hf⟩
  filter_upwards [mix9_interior h.nn] with t ht
  by_cases hs : cap10Free p t
  · rw [slide10Ray,indicator_of_mem (show t ∈ {t | cap10Free p t} from hs)]
    have he := hd t hs
    rw [zero_mul,zero_add] at he
    obtain ⟨u,hu,hp⟩ := hs
    rw [← he,exp_log (hp.trans_le (h.mono hu.le))]
  rw [slide10Ray,indicator_of_not_mem (show t ∉ {t | cap10Free p t} from hs)]
  exact ht.resolve_left hs

theorem slide10_ray_law {x C : ℝ} {S : Set ℝ} (hs : Slide10Ray S) (hc : 0 < C)
    (hx : 0 ≤ x) (hm : (∫ t, osc9Density x (slide10Ray S C) t) = 1)
    (h5 : cap10M x (slide10Ray S C) ≤ 5) : Cap10Law x (slide10Ray S C) := by
  have hu {a b : ℝ} (ha : a ∈ S) (hab : a ≤ b) : b ∈ S := by
    rcases hs with rfl|⟨t,_,rfl⟩
    · exact mem_univ _
    exact lt_of_lt_of_le ha hab
  have hn (a : ℝ) : 0 ≤ slide10Ray S C a := by
    unfold slide10Ray
    by_cases h : a ∈ S
    · rw [indicator_of_mem h]
      exact hc.le
    simp [indicator_of_not_mem h]
  refine ⟨hx,?_,hn,?_,hm,h5⟩
  · intro a b hab
    by_cases ha : a ∈ S
    · simp only [slide10Ray,indicator_of_mem ha,indicator_of_mem (hu ha hab),le_refl]
    exact (show slide10Ray S C a = 0 from indicator_of_not_mem ha _).trans_le (hn b)
  rintro a b c hab hbc ⟨u,hu',hp⟩
  have hv : u ∈ S := by
    by_contra h
    rw [slide10Ray,indicator_of_not_mem h] at hp
    exact (lt_irrefl _) hp
  have ha := hu hv hu'.le
  have hb := hu ha hab.le
  simp only [slide10Ray,indicator_of_mem ha,indicator_of_mem hb,indicator_of_mem (hu hb hbc.le),
    sub_self,zero_mul,le_refl]

end Selection
