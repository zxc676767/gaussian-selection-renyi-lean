import Run18RateConeBase
import Run18RecoverTailLift

/-! The fixed-mass tail of the law recovered at the exact entropy is precisely the requested vector, even if some of its entries vanish. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem rateback18_index (p : Fin (n+1) → ℝ) (u m : ℝ) :
    ratecone18T p 0 u m = fun k => recovertail18Q p k * m := by
  funext k
  rw [ratecone18T,tailwidth18Y,tailmass18Delete,Fin.succAbove_zero_apply,ratemass18S,
    div_div_div_cancel_right₀ (centerlaw18_radius _).ne',recovertail18Q]

theorem rateback18_recover (hp : 0 < m) (hv : v ∈ shiftpair18Set n m)
    (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) :
    ratecone18T (recovertail18Lift (1+u) h m v) 0 u m = v := by
  rw [rateback18_index,recovertail18Lift,recovertail18_index
    (recovertail18_normalize hp hv) (lt_add_of_pos_right _ hu) hh]
  funext k
  exact div_mul_cancel₀ (v k) hp.ne'

theorem rateback18_path (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : v ∈ shiftpair18Set n m) :
    ∀ᶠ i in F, ratecone18T (recovertail18Lift (1+b i) (f i) m v) 0 (b i) m = v := by
  filter_upwards [centerlaw18_domain hp hb hm,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
  exact rateback18_recover hp hv hu hi.2.1

end Selection
