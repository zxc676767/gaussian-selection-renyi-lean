import Rank8Max
import Rank8Min
import Cert8Original
import Cert8Fit

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

/-- A single condition on 31 functions, shared by all orders and laws. -/
def RankGrid := ∀ y ∈ Ioo (-3:ℝ) 3, gridTests y

theorem rank_grid (hc : Cert8Tight ∨ Cert8All) : RankGrid := by
  intro y hy
  rcases hc with hc|hc
  · exact zone_31_sufficient (cert8_original hc) (Ioo_subset_Icc_self hy)
  exact cert8_grid hc (Ioo_subset_Icc_self hy)

/-- Only three labels are needed in the remaining local test.
Equality of two offsets is allowed. -/
def RankThree (γ : ℝ) :=
  ∀ {m : ℕ} {u w : Fin m → ℝ} {i j k : Fin m}, Law u →
    (positiveSupport u).card = 3 → 0 < u i → 0 < u j → 0 < u k →
    i ≠ j → i ≠ k → j ≠ k → w k ≤ w j → w j ≤ w i → w k < w i →
    w i-w k < 9/2 →
    0 < divided (scorePower u w γ) (w i) (w j) - divided (scorePower u w γ) (w j) (w k)

theorem rank_grid_secant (hp : Law p) (ha : 1.23 ≤ α)
    (ht : RankGrid)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v j ≤ v i) (h2 : v k ≤ v j) (h3 : v k < v i)
    (hb : ∀ l, 0 < p l → v k ≤ v l)
    (hN : (positiveSupport p).card = 3 → ∃ γ, 1 < γ ∧ γ ≤ α ∧ RankThree γ) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  rcases lt_or_ge (v i - v k) (9/2) with hd|hd
  swap
  · exact large_gap_secant hp hi hj hij h1 h2 hd (β := α-1) (by linarith)
  by_cases hsz : 4 ≤ (positiveSupport p).card
  · obtain ⟨l,hl,hil,hjl,hkl⟩ := tilt_spare hsz i j k
    have he := tilt_triple_envelope hi hj hk hl hij hik hil hjk hjl hkl h3.le h2 (hb l hl)
    have hm := zone_reference_ratio hp gridRate_valid ht (by linarith : 0.23 ≤ α-1) he
    exact tilt_weight_short (β := α-1) (κ := 0.091) (v := v) hp (by linarith)
      (by norm_num) (by norm_num) h2 h1 h3 hd.le hm
  have hh : ({i,j,k} : Finset (Fin n)) ⊆ positiveSupport p := by
    simp [Finset.insert_subset_iff,mem_positiveSupport,hi,hj,hk]
  have hc := card_le_card hh
  simp [hij,hik,hjk] at hc
  have hn : (positiveSupport p).card = 3 := by omega
  obtain ⟨γ,hγ,hγα,htest⟩ := hN hn
  exact scorePower_secant_transfer hp v h1 h2 hγ hγα
    (htest hp hn hi hj hk hij hik hjk h2 h1 h3 hd)

end Selection
