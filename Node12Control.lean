import Node12Rows
import Node12Spread

noncomputable section
namespace Selection

def node12Code (d : Bool) (v : Node12Pair) : ℕ := if d then v.1 else v.2

def Node12Enclosed (d : Bool) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, Node12Site i j →
    |10^16*g i j - (node12Code d (node12At i j) : ℝ)| ≤ 1

theorem node12_bounds {d : Bool} {g : ℕ → ℕ → ℝ} (he : Node12Enclosed d g)
    {i j : ℕ} (h : Node12Site i j) :
    0.0000044 ≤ g i j ∧ g i j ≤ 1 := by
  have hh : node12Within (node12Code d (node12At i j)) = true := by
    cases d
    · exact (node12_at h).1.1.2
    · exact (node12_at h).1.1.1
  simp only [node12Within,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h1 : 44000000001 ≤ (node12Code d (node12At i j):ℝ) := by exact_mod_cast hh.1
  have h2 : (node12Code d (node12At i j):ℝ)+1 ≤ 10^16 := by exact_mod_cast Nat.succ_le_of_lt hh.2
  obtain ⟨hl,hu⟩ := abs_le.mp (he i j h)
  constructor <;> linarith only [h1,h2,hl,hu]

theorem node12_edges {d : Bool} {g : ℕ → ℕ → ℝ} (he : Node12Enclosed d g)
    {i j a b : ℕ} (h : Node12Site i j) (h' : Node12Site a b)
    (hn : node12Near (node12At i j) (node12At a b) = true) :
    Node12Similar (g i j) (g a b) := by
  have hh : node12Close (node12Code d (node12At i j)) (node12Code d (node12At a b)) = true := by
    simp only [node12Near,Bool.and_eq_true] at hn
    cases d
    · exact hn.2
    · exact hn.1
  simp only [node12Close,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h1 : 500*((node12Code d (node12At i j):ℝ)+1)+521 ≤
      521*(node12Code d (node12At a b):ℝ) := by exact_mod_cast hh.1
  have h2 : 500*((node12Code d (node12At a b):ℝ)+1)+521 ≤
      521*(node12Code d (node12At i j):ℝ) := by exact_mod_cast hh.2
  obtain ⟨hl,hu⟩ := abs_le.mp (he i j h)
  obtain ⟨hl',hu'⟩ := abs_le.mp (he a b h')
  constructor <;> linarith only [h1,h2,hl,hu,hl',hu']

def Node12Center (a b : ℕ) := a ≤ 92 ∧ b ≤ 192 ∧ a+b ≤ 192

theorem node12_site {a b i j : ℕ} (hc : Node12Center a b)
    (hi : i ∈ circle12Idx) (hj : j ∈ circle12Idx) : Node12Site (a+i) (b+j) := by
  unfold Node12Site
  unfold Node12Center at hc
  rw [circle12Idx,Finset.mem_range] at hi hj
  omega

theorem node12_horiz {d : Bool} {g : ℕ → ℕ → ℝ} (he : Node12Enclosed d g)
    {a b i j : ℕ} (hc : Node12Center a b) (hi : i ∈ circle12Idx) (hj : j ∈ circle12Idx) :
    |g (a+i) (b+j)-g (a+i) (b+11)| ≤ (circle12r j-1)*g (a+i) (b+11) := by
  apply node12_spread (f := fun k => g (a+i) (b+k)) _ hj
  intro k hk hk0
  have hp := node12_site hc hi hk
  have hn := (node12_at hp).1.2
  rw [if_neg (by omega : b+k ≠ 0),show b+k-1 = b+(k-1) by omega] at hn
  exact node12_edges he hp (node12_site hc hi (by
    rw [circle12Idx,Finset.mem_range] at hk ⊢
    omega)) hn

theorem node12_vert {d : Bool} {g : ℕ → ℕ → ℝ} (he : Node12Enclosed d g)
    {a b i j : ℕ} (hc : Node12Center a b) (hi : i ∈ circle12Idx) (hj : j ∈ circle12Idx) :
    |g (a+i) (b+j)-g (a+11) (b+j)| ≤ (circle12r i-1)*g (a+11) (b+j) := by
  apply node12_spread (f := fun k => g (a+k) (b+j)) _ hi
  intro k hk hk0
  have hp := node12_site hc hk hj
  have hn := (node12_at hp).2
  rw [show a+k-1 = a+(k-1) by omega] at hn
  exact node12_edges he hp (node12_site hc (by
    rw [circle12Idx,Finset.mem_range] at hk ⊢
    omega) hj) hn

end Selection
