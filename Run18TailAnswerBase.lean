import Run18TailTransferBase
import Orbit12Profile

/-! The shifted and normalized exact optimum, in terms of the
finite-dimensional answer already constructed in the project. -/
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

def tailans18Z (upper : Bool) (n : ℕ) (u h : ℝ) :=
  (√(centerlaw18K u))^3 * (orbit11Answer upper (n+1) (1+u) h / centerlaw18R u -
    centererr18R u * (tailcharge18B u h / (1+u)))

theorem tailans18_eq (hu : 1 < 1+u) (ho : Orbit11Opt upper (1+u) h p) :
    tailans18Z upper n u h = tailwidth18Z p u h := by
  rw [tailans18Z,ho.width12 hu,tailwidth18Z]

theorem tailans18_select [NeZero n] (upper : Bool) (u h : ℝ) :
    ∃ p : Fin (n+1) → ℝ, ∃ j : Fin (n+1),
      h ∈ Ioo (0:ℝ) (log 2) ∧ 1 < 1+u →
        Orbit11Opt upper (1+u) h p ∧ ∀ k, p k ≤ p j := by
  by_cases hx : h ∈ Ioo (0:ℝ) (log 2) ∧ 1 < 1+u
  · have hn : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by
      exact_mod_cast (show 2 ≤ n+1 by have := NeZero.ne n; omega)
    have he : h ∈ Icc (0:ℝ) (log ((n+1:ℕ):ℝ)) :=
      ⟨hx.1.1.le,hx.1.2.le.trans (log_le_log (by norm_num) hn)⟩
    obtain ⟨p,hp⟩ := orbit12_achieved upper hx.2 he
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
    exact ⟨p,j,fun _ => ⟨hp,fun k => hj k (Finset.mem_univ k)⟩⟩
  exact ⟨0,0,fun hi => (hx hi).elim⟩

end Selection
