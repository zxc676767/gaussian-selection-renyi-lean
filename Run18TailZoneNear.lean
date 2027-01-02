import Run18TailTieWindow
import Run18TailRegionLocal

/-! A tolerance truncates each open window without creating ambiguous decisions at the boundaries. -/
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

def tailzone18Near (n d : ℕ) (ε m : ℝ) : Prop :=
  0 < d ∧ d < n ∧ m ∈ tailtie18Window d ∧ |m-rung18Next d| < ε

theorem tailzone18_unique {ε : ℝ} (hd : tailzone18Near n d ε m)
    (hl : tailzone18Near n l ε m) : d = l := by
  rcases lt_trichotomy d l with he|he|he
  · exact (lt_irrefl _ (tailtie18_order he hd.2.2.1 hl.2.2.1)).elim
  · exact he
  exact (lt_irrefl _ (tailtie18_order he hl.2.2.1 hd.2.2.1)).elim

theorem tailzone18_hit {ε : ℝ} (he : 0 < ε) (hd : 0 < d) (hn : d < n)
    (hg : Tendsto g F (𝓝 (rung18Next d))) :
    ∀ᶠ i in F, tailzone18Near n d ε (g i) := by
  have ho : IsOpen (tailtie18Window d) := isOpen_Ioo
  filter_upwards [hg.eventually (ho.mem_nhds (tailtie18_inside hd)),
    Metric.tendsto_nhds.mp hg ε he] with i hi ht
  rw [Real.dist_eq] at ht
  exact ⟨hd,hn,hi,ht⟩

theorem tailzone18_safe [NeZero n] {ε : ℝ} (he : 0 < ε) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, (¬ ∃ d, tailzone18Near n d ε (centerlaw18M (b i) (f i))) →
      tailflat18Class n (1+b i) (f i) (rung18Index n (centerlaw18M (b i) (f i))) := by
  by_cases hx : tailflat18Off n m
  · exact (tailreg18_path hp hx hb hm).mono fun _ hi _ => hi
  unfold tailflat18Off at hx
  push_neg at hx
  obtain ⟨d,hd,hn,rfl⟩ := hx
  exact (tailzone18_hit he hd hn hm).mono fun _ hi h => (h ⟨d,hi⟩).elim

end Selection
