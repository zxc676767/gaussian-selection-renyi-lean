import Run18TailFlatBlock
import Run18TailWidthBase
import Run18FillCard

/-! Exact tail at finite order, with the original labels of all zero coordinates retained. -/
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

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailflat18_delete (hp : Law p) (hl : 0 < l) (ht : TwoPattern p 1 l)
    (hj : ∀ k, p k ≤ p j) (u : ℝ) :
    ∃ S : Finset (Fin n), S.card = l ∧
      tailwidth18Y p j u = fill18Pad ((1-p j)/centerlaw18R u) S := by
  obtain ⟨x,y,ht⟩ := ht
  have hx := tailflat18_top ht Nat.one_pos hj
  have hn : y ≠ p j := by rw [hx]; exact ht.2.1.ne
  have hc := (tailflat18_card hn).trans ht.2.2.2.1
  have he : 1-p j = (l:ℝ)*y := by
    have h1 := ht.total.mp hp
    rw [Nat.cast_one,one_mul] at h1
    rw [hx]
    linarith only [h1]
  refine ⟨tailflat18Block p j y,hc,?_⟩
  funext k
  rw [tailwidth18Y,tailmass18Delete,fill18Pad,hc,he]
  by_cases hk : k ∈ tailflat18Block p j y
  · have hy : p (j.succAbove k) = y := (mem_massClass (p:=fun i => p (j.succAbove i))).mp hk
    rw [if_pos hk,hy,mul_div_assoc,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hl).ne']
  have hz := (tailflat18_other ht hx k).resolve_left (fun e => hk (mem_massClass.mpr e))
  rw [if_neg hk,hz,zero_div]

end Selection
