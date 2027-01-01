import Run18QuotaSmall
import Run18QuotaPair

/-! At a binary entropy level, the optimizing distribution has two leading
labels and a uniformly small remainder. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {a u x y z : ℝ} {i j : Fin n}

theorem quota18_labels (hl : Orbit11Levels p 1 1 (n-1-1) x y z) :
    ∃ i j, i ≠ j ∧ p i = x ∧ p j = y ∧ (∀ k, p k ≤ p i) ∧
      ∀ k, k ≠ i → k ≠ j → p k ≤ z := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hl.cardA
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hl.cardB
  have hei : p i = x := mem_massClass.mp (by rw [hi]; simp)
  have hej : p j = y := mem_massClass.mp (by rw [hj]; simp)
  have hij : i ≠ j := fun h => hl.top.ne (hej.symm.trans (h ▸ hei))
  refine ⟨i,j,hij,hei,hej,fun k => (hl.upper k).trans_eq hei.symm,?_⟩
  intro k hki hkj
  rcases hl.cover k with h|h|h|h
  · have he := mem_massClass.mpr h
    rw [hi,Finset.mem_singleton] at he
    exact (hki he).elim
  · have he := mem_massClass.mpr h
    rw [hj,Finset.mem_singleton] at he
    exact (hkj he).elim
  · exact h.le
  · exact h.trans_le hl.pos.le

theorem quota18_tail [NeZero n] (hn : 2 < n) (hij : i ≠ j)
    (hu : u ∈ Ioo (0:ℝ) (1/2)) (ha : 1 < a)
    (hs : (a-1)*(1+log n) ≤ 1/400) (hd : tail18Gap n (a-1) ≤ -log (1-u))
    (hp : Orbit11Opt true a (entropy a (quota18Vec i j u)) p) :
    ∃ k l, k ≠ l ∧ (∀ j, p j ≤ p k) ∧
      ∀ j, j ≠ k → j ≠ l → p j ≤ tail18Radius (a-1)/(n:ℝ)^2 := by
  obtain ⟨hl,hh⟩ := quota18_pair_entropy hij ha hu
  have hc : log 2 < log (n:ℝ) := Real.log_lt_log (by norm_num) (by exact_mod_cast hn)
  obtain ⟨x,y,z,hq,hz,_⟩ :=
    (tail18_bands (j := 1) (by omega) (by omega : 1 < n) ha hs
      (by simpa using hd.trans hl) (by convert hh.le using 1; norm_num) (hh.trans hc)).1 hn p hp
  obtain ⟨k,l,he,_,_,hf,hg⟩ := quota18_labels hq
  exact ⟨k,l,he,hf,fun j h1 h2 => (hg j h1 h2).trans hz.le⟩

end Selection
