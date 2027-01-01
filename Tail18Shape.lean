import Tail18Delete
import Tail18Split

/-! A computable entropy interval for the exact multiplicities of every
maximizer, with separation of the middle and lowest positive masses. -/
noncomputable section
open Real Set
namespace Selection

variable {n j : ℕ} [NeZero n] {p : Fin n → ℝ} {a h D : ℝ}

theorem tail18_shape (ha : 1 < a) (hj : 0 < j) (hn : j+1 < n)
    (hs : (a-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10)
    (hd : (n:ℝ)*exp (-D) < 1)
    (hh : tail18Level j (n-j) a (exp (-D)) ≤ h) (hu : h ≤ log ((j:ℝ)+1))
    (ho : Orbit11Opt true a h p) :
    ∃ x y z, Orbit11Levels p j 1 (n-j-1) x y z ∧ z < exp (-D) ∧ exp (-D) ≤ y := by
  have hl : 0 < n-j := by omega
  have he : j+(n-j) = n := by omega
  have hb := (tail18_range hj hl ha (exp_pos (-D))
    (by rw [← Nat.cast_add,he]; exact hd)).1
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h0 := ((log_nonneg hj').trans_lt hb).trans_le hh
  have hc := tail18_count ho.1 ha hj hl he (exp_pos (-D)) hd
    (hh.trans_eq ho.2.1.symm)
  obtain ⟨k,l,m,x,y,z,L,hsum,hk,hll,hz⟩ := tail18_split ha h0 hn hu hs ho
  have hm : m < n-j := by
    rw [← L.cardC]
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hc
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_massClass.mp hi).trans_lt hz⟩
  have hy : exp (-D) ≤ y := by
    by_contra! hy
    have hc' : ((massClass p x)ᶜ : Finset (Fin n)).card < n-j := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hc
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases L.cover i with e|e|e|e
      · exact ((Finset.mem_compl.mp hi) (mem_massClass.mpr e)).elim
      · exact e.trans_lt hy
      · exact e.trans_lt hz
      exact e.trans_lt (exp_pos _)
    rw [Finset.card_compl,Fintype.card_fin,L.cardA] at hc'
    omega
  refine ⟨x,y,z,?_,hz,hy⟩
  rwa [show k = j by omega,show l = 1 by omega,show m = n-j-1 by omega] at L

end Selection

