import D17Rows

noncomputable section
namespace Selection

def diag17Code (d : Bool) (v : Diag17Pair) : ℕ := if d then v.1 else v.2

def Diag17Enclosed (d : Bool) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, Node12Site i j →
    |10^10*g i j - (diag17Code d (diag17At i j) : ℝ)| ≤ 1

theorem diag17_bounds {d : Bool} {g : ℕ → ℕ → ℝ} (he : Diag17Enclosed d g)
    {i j : ℕ} (h : Node12Site i j) :
    0.0000044 ≤ g i j ∧ g i j ≤ 1 := by
  have hh : diag17Within (diag17Code d (diag17At i j)) = true := by
    cases d
    · exact (diag17_at h).1.1.2
    · exact (diag17_at h).1.1.1
  simp only [diag17Within,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h1 : 44001 ≤ (diag17Code d (diag17At i j):ℝ) := by exact_mod_cast hh.1
  have h2 : (diag17Code d (diag17At i j):ℝ)+1 ≤ 10^10 := by exact_mod_cast Nat.succ_le_of_lt hh.2
  obtain ⟨hl,hu⟩ := abs_le.mp (he i j h)
  constructor <;> linarith only [h1,h2,hl,hu]

theorem diag17_edges {d : Bool} {g : ℕ → ℕ → ℝ} (he : Diag17Enclosed d g)
    {i j a b : ℕ} (h : Node12Site i j) (h' : Node12Site a b)
    (hn : diag17Near (diag17At i j) (diag17At a b) = true) :
    Node12Similar (g i j) (g a b) := by
  have hh : diag17Close (diag17Code d (diag17At i j)) (diag17Code d (diag17At a b)) = true := by
    simp only [diag17Near,Bool.and_eq_true] at hn
    cases d
    · exact hn.2
    · exact hn.1
  simp only [diag17Close,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h1 : 500*((diag17Code d (diag17At i j):ℝ)+1)+521 ≤
      521*(diag17Code d (diag17At a b):ℝ) := by exact_mod_cast hh.1
  have h2 : 500*((diag17Code d (diag17At a b):ℝ)+1)+521 ≤
      521*(diag17Code d (diag17At i j):ℝ) := by exact_mod_cast hh.2
  obtain ⟨hl,hu⟩ := abs_le.mp (he i j h)
  obtain ⟨hl',hu'⟩ := abs_le.mp (he a b h')
  constructor <;> linarith only [h1,h2,hl,hu,hl',hu']

theorem diag17_horiz {d : Bool} {g : ℕ → ℕ → ℝ} (he : Diag17Enclosed d g)
    {a b i j : ℕ} (hc : Node12Center a b) (hi : i ∈ circle12Idx) (hj : j ∈ circle12Idx) :
    |g (a+i) (b+j)-g (a+i) (b+11)| ≤ (circle12r j-1)*g (a+i) (b+11) := by
  apply node12_spread (f := fun k => g (a+i) (b+k)) _ hj
  intro k hk hk0
  have hp := node12_site hc hi hk
  have hn := (diag17_at hp).1.2
  rw [if_neg (by omega : b+k ≠ 0),show b+k-1 = b+(k-1) by omega] at hn
  exact diag17_edges he hp (node12_site hc hi (by
    rw [circle12Idx,Finset.mem_range] at hk ⊢
    omega)) hn

theorem diag17_vert {d : Bool} {g : ℕ → ℕ → ℝ} (he : Diag17Enclosed d g)
    {a b i j : ℕ} (hc : Node12Center a b) (hi : i ∈ circle12Idx) (hj : j ∈ circle12Idx) :
    |g (a+i) (b+j)-g (a+11) (b+j)| ≤ (circle12r i-1)*g (a+11) (b+j) := by
  apply node12_spread (f := fun k => g (a+k) (b+j)) _ hi
  intro k hk hk0
  have hp := node12_site hc hk hj
  have hn := (diag17_at hp).2
  rw [show a+k-1 = a+(k-1) by omega] at hn
  exact diag17_edges he hp (node12_site hc (by
    rw [circle12Idx,Finset.mem_range] at hk ⊢
    omega) hj) hn

end Selection
