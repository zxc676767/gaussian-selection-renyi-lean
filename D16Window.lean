import D16Bridge
import D16Box

noncomputable section
open Real Set
namespace Selection

/-- A two-dimensional test domain. Its two axes and the triple tie
are excluded by the strict hypotheses. -/
def D16Domain (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ x < 16/9 ∧ 0.006 < x+y ∧ x+y < 4 ∧
    0.001 < min12C x y ∧ log (min12A x y / min12B x y) < 2 ∧
    log (min12B x y / min12C x y) < 6

def D16Check (t : ℝ) := ∀ x y : ℝ, D16Domain x y → 0 < d16Kernel x y t

theorem d16_uniform_iff :
    (∀ t ∈ Icc (1/8:ℝ) (1/4), D16Check t) ↔ D16Check (1/8) ∧ D16Check (1/4) := by
  constructor
  · exact fun h => ⟨h _ ⟨le_rfl,by norm_num⟩,h _ ⟨by norm_num,le_rfl⟩⟩
  rintro ⟨h1,h2⟩ t ht x y hxy
  exact d16_kernel_interval hxy.1 hxy.2.1 (by norm_num) (by norm_num) ht
    (h1 x y hxy) (h2 x y hxy)

variable {n : ℕ} {u v : Fin n → ℝ} {i j k : Fin n} {α h T η : ℝ}

theorem PriceSolution.d16_window (hs : PriceSolution α h u v) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) (hdia : D16 α u v) :
    v i = 0 ∧ 1.135 < α ∧ α < triadOrder-4.5/10^14 ∧ h < log 3-0.00000036 ∧
    D16Domain (-v k) (v k-v j) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  obtain ⟨h0,hg,hα,hh⟩ := hs.d16_cut ha hj hjk hki hn hdia
  have hu : α ≤ 1.25 := by linarith only [hα,triad_interval.2]
  have hm := d16_middle hj hjk hki hn
  have hlo : 1.135 < α := by
    by_contra! h
    exact hs.d16_triad12_wide_test triad12_closed ha (by linarith only [h]) hj hjk hki hm hdia
  obtain ⟨h4,h6,hj',_⟩ := hs.d16_anchor11_domain ha hu hj hjk hki hm hdia
  have hR := (hs.d16_inter11_regular_triad ha hu hj hjk hki hm hdia).2
  obtain ⟨_,hx,hy,_⟩ := hs.d16_triad11_tilt ha hj hjk hki hm hdia
  have hp := hs.min12_labels hn hj hjk hki
  dsimp only at hp
  rw [h0,zero_sub] at hp
  refine ⟨h0,hlo,hα,hh,hx,hy,hR.2.2.1,?_,?_,?_,?_,?_⟩
  · linarith only [hg]
  · linarith only [h4]
  · rwa [hp.2.2.1]
  · rw [hp.1,hp.2.1]
    exact hR.2.1
  rwa [hp.2.1,hp.2.2.1]

/-- Localization from stationarity and a single direction only.
Failure of at least one of the two dyadic tests is necessary. -/
theorem PriceSolution.d16_localize (hs : PriceSolution α h u v) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, v l = η + T * (u l)^(α-1))
    (hw : diagonalTest α T u v (blockStep u i j 1 ((v k-v j)/(v i-v k)))) :
    1.135 < α ∧ α < triadOrder-4.5/10^14 ∧ h < log 3-0.00000036 ∧
    D16Domain (-v k) (v k-v j) ∧
    (d16Kernel (-v k) (v k-v j) (1/8) ≤ 0 ∨ d16Kernel (-v k) (v k-v j) (1/4) ≤ 0) := by
  have hd := d16_one hj hjk hki hn (hs.ordered ha (hj.trans hjk) hki) hT hc hw
  obtain ⟨_,hl,hu,hh,hD⟩ := hs.d16_window ha hj hjk hki hn hd
  refine ⟨hl,hu,hh,hD,hs.d16_bad_endpoint ha hj hjk hki hn hT hc hw
    (by norm_num) (by norm_num) ⟨?_,?_⟩⟩
  · linarith only [hl]
  linarith only [hu,triad_interval.2]

/-- Conditional final step. The two universal positivity statements
are explicit hypotheses whose numerical verification is still open. -/
theorem PriceSolution.d16_exclude_of_checks (hs : PriceSolution α h u v)
    (hL : D16Check (1/8)) (hR : D16Check (1/4)) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, v l = η + T * (u l)^(α-1)) :
    ¬ diagonalTest α T u v (blockStep u i j 1 ((v k-v j)/(v i-v k))) := by
  intro hw
  obtain ⟨_,_,_,hD,hbad⟩ := hs.d16_localize ha hj hjk hki hn hT hc hw
  exact hbad.elim (hL _ _ hD).not_le (hR _ _ hD).not_le

end Selection