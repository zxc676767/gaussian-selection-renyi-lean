import Run18Single

/-! Closed entropy endpoints and infeasible inputs, for either extremum. -/
noncomputable section
open Real Set
namespace Selection

def run18Atom (n : ℕ) (i j : Fin n) : ℝ := if i = j then 1 else 0
def run18Flat (n : ℕ) := fun _ : Fin n => ((n:ℝ)⁻¹)

variable {n : ℕ} [NeZero n] {a h : ℝ} {p : Fin n → ℝ}

omit [NeZero n] in
theorem run18_atom (ha : 1 < a) (hp : Law p) (he : entropy a p = 0) :
    ∃ i, p = run18Atom n i := by
  have hc := (entropy_eq_zero_iff hp ha).mp he
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have ht := (entropy_eq_log_support_iff hp ha).mp (by rw [hc,he];simp)
  refine ⟨i,?_⟩
  funext j
  by_cases e : i = j
  · subst j
    simpa [run18Atom,hc] using ht i (by simp [hi])
  have hj : p j = 0 := by
    apply le_antisymm _ (hp.1 _)
    apply le_of_not_gt
    intro hp'
    have hj' := mem_positiveSupport.mpr hp'
    rw [hi,Finset.mem_singleton] at hj'
    exact e hj'.symm
  simp [run18Atom,e,hj]

omit [NeZero n] in
theorem run18_atom_injective (n : ℕ) : Function.Injective (run18Atom n) := by
  intro i j he
  by_contra h
  have e := congrFun he j
  simp [run18Atom,h] at e

omit [NeZero n] in
theorem run18_atom_swap (i j : Fin n) :
    run18Atom n j = run18Atom n i ∘ Equiv.swap i j := by
  let σ := Equiv.swap i j
  have hσ : σ j = i := Equiv.swap_apply_right i j
  funext k
  have he : i = σ k ↔ j = k := by rw [←hσ];exact σ.injective.eq_iff
  change run18Atom n j k = run18Atom n i (σ k)
  simp only [run18Atom,he]

theorem run18_zero (upper : Bool) (ha : 1 < a) (n : ℕ) [NeZero n] :
    {p : Fin n → ℝ | Orbit11Opt upper a 0 p} = range (run18Atom n) := by
  have hn : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n from NeZero.pos n))
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) upper ha ⟨le_rfl,hn⟩
  obtain ⟨i,hi⟩ := run18_atom ha hp.1 hp.2.1
  ext q
  constructor
  · intro hq
    obtain ⟨j,hj⟩ := run18_atom ha hq.1 hq.2.1
    exact ⟨j,hj.symm⟩
  rintro ⟨j,rfl⟩
  rw [run18_atom_swap i j,←hi]
  cases upper
  · exact full18_permute hp _
  exact tail18_permute hp _

theorem run18_flat (upper : Bool) (ha : 1 < a) (n : ℕ) [NeZero n] :
    {p : Fin n → ℝ | Orbit11Opt upper a (log n) p} = {run18Flat n} := by
  have hn : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n from NeZero.pos n))
  have he (p : Fin n → ℝ) (hp : Orbit11Opt upper a (log n) p) : p = run18Flat n :=
    funext ((entropy_eq_log_iff hp.1 ha).mp hp.2.1)
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) upper ha ⟨hn,le_rfl⟩
  ext q
  rw [mem_singleton_iff]
  exact ⟨he q,fun hq => (hq.trans (he p hp).symm).symm ▸ hp⟩

theorem run18_empty (upper : Bool) (ha : 1 < a) (hh : h ∉ Icc 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt upper a h p} = ∅ := by
  ext p
  constructor
  · intro hp
    exact (hh ((entropy_attainable_iff (NeZero.pos n) ha h).mp ⟨p,hp.1,hp.2.1⟩)).elim
  simp

end Selection

