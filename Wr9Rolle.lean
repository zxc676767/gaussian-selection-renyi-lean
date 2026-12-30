import MillsConvex
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

noncomputable section
open Set Real
open scoped ENat
namespace Selection

theorem wr9_select {S : Set ℝ} (h : 4 < S.encard) :
    ∃ u : Fin 5 → ℝ, StrictMono u ∧ ∀ i, u i ∈ S := by
  have hk : ((5 : ℕ) : ℕ∞) ≤ S.encard := by
    have h' := Order.add_one_le_of_lt h
    norm_num at h' ⊢
    exact h'
  obtain ⟨t,ht,hc⟩ := exists_subset_encard_eq hk
  have hf : t.Finite := (encard_le_coe_iff.mp hc.le).1
  rw [hf.encard_eq_coe_toFinset_card] at hc
  have he : hf.toFinset.card = 5 := by exact_mod_cast hc
  exact ⟨_,(hf.toFinset.orderEmbOfFin he).strictMono,
    fun i => ht (hf.mem_toFinset.mp (hf.toFinset.orderEmbOfFin_mem he i))⟩

theorem wr9_rolle {n : ℕ} {f g b : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t * b t) t)
    (hb : ∀ t, 0 < b t)
    (u : Fin (n+1) → ℝ) (hu : StrictMono u) (hf : ∀ i, f (u i) = 0) :
    ∃ v : Fin n → ℝ, StrictMono v ∧ ∀ i, g (v i) = 0 := by
  have h' (i : Fin n) : ∃ t ∈ Ioo (u i.castSucc) (u i.succ), g t = 0 := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero (hu (Fin.castSucc_lt_succ i))
      hc.continuousOn ((hf _).trans (hf _).symm)
    rw [(h t).deriv] at he
    exact ⟨t,ht,(mul_eq_zero.mp he).resolve_right (hb t).ne'⟩
  choose v hv he using h'
  refine ⟨v,?_,he⟩
  intro i j hij
  have hs : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact hij
  exact (hv i).2.trans ((hu.monotone hs).trans_lt (hv j).1)

end Selection
