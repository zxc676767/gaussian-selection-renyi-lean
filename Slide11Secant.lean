import Slide11Margin
import Rank8Grid
import Rank8Max
import Rank8Min
import Cert8Original
import Cert8Fit

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

theorem slide11_rank_secant (hp : Law p) (ha : 1.23 ≤ α)
    (ht : Slide11Span (-30000000) 30000000)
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
    have hm := zone_ratio (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
      (gaussianJ_twice hp v) (by linarith : 0.23 ≤ α-1)
      (fun _ hy => slide11_margin hp he ht hy)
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
