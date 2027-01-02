import Run18TailAnswerBase
import Run18TailTransferScore

/-! Realize the exact optimum throughout the critical window and
pass directly to its limit, with no assumed path of optimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {c : ℕ}

theorem tailans18_achieve [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) (upper : Bool) :
    ∃ P : ι → Fin (n+1) → ℝ, ∃ J : ι → Fin (n+1),
      ∀ᶠ i in F, Orbit11Opt upper (1+b i) (f i) (P i) ∧ ∀ k, P i k ≤ P i (J i) := by
  choose P J hP using fun i => tailans18_select (n:=n) upper (b i) (f i)
  refine ⟨P,J,?_⟩
  filter_upwards [centerlaw18_domain hp hb hm] with i hi
  exact hP i ⟨hi.2.1,hi.1⟩

theorem tailans18_limit [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hw : tailpass18Win upper m w) :
    Tendsto (fun i => tailans18Z upper n (b i) (f i)) F
      (𝓝 (tailtay18C*shiftpair18Cost w)) := by
  obtain ⟨P,J,hv⟩ := tailans18_achieve (n:=n) hp hb hm upper
  apply (tailpass18_value hp hb hm hv hw).congr'
  filter_upwards [hv,centerlaw18_domain hp hb hm] with i hi ht
  exact (tailans18_eq ht.1 hi.1).symm

end Selection
