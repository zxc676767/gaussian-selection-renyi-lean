import Cap10Right
import Cap10Closed
import Cap10Helly

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def cap10Values (s : Set ℝ) := {d : ℝ | ∃ x ∈ s, ∃ p : ℝ → ℝ, Cap10Law x p ∧ cap10D x p = d}

/-- Compactness at the score cap for an arbitrary closed set of allowed offsets.
No common bound on the monotone factors is assumed. -/
theorem cap10_compact {s : Set ℝ} (hs : IsClosed s) : IsCompact (cap10Values s) := by
  apply IsSeqCompact.isCompact
  intro d hd
  have he (i : ℕ) : ∃ x ∈ s, ∃ p : ℝ → ℝ, Cap10Law x p ∧ cap10D x p = d i := hd i
  choose x hx p hp hv using he
  have hx' (i : ℕ) : x i ∈ Icc (0:ℝ) 10 := ⟨(hp i).offset,(hp i).x_le⟩
  obtain ⟨y,_,σ,hσ,hy⟩ := isCompact_Icc.tendsto_subseq hx'
  have hys : y ∈ s := hs.mem_of_tendsto hy (Eventually.of_forall fun n => hx (σ n))
  obtain ⟨q,τ,hτ,hq⟩ := cap10_helly (p := p ∘ σ) (B := cap10B) (fun i => (hp (σ i)).mono)
    (fun i t => ⟨(hp _).nn t,(hp _).uniform t⟩)
  obtain ⟨hl,ht⟩ := cap10_closed (p := p ∘ (σ ∘ τ)) (x := x ∘ (σ ∘ τ)) (B := cap10B)
    (fun i => hp _) (fun i t => (hp _).uniform t) (hy.comp hτ.tendsto_atTop) hq
  refine ⟨cap10D y q,⟨y,hys,q,hl,rfl⟩,σ ∘ τ,hσ.comp hτ,?_⟩
  exact ht.congr' (Eventually.of_forall fun i => hv (σ (τ i)))

theorem cap10_attained {s : Set ℝ} (hs : IsClosed s) {x : ℝ} (hx : x ∈ s)
    {p : ℝ → ℝ} (hp : Cap10Law x p) :
    ∃ y ∈ s, ∃ q : ℝ → ℝ, Cap10Law y q ∧
      ∀ z ∈ s, ∀ r : ℝ → ℝ, Cap10Law z r → cap10D z r ≤ cap10D y q := by
  obtain ⟨d,⟨y,hy,q,hq,rfl⟩,hmax⟩ := (cap10_compact hs).exists_isMaxOn
    ⟨cap10D x p,x,hx,p,hp,rfl⟩ (continuousOn_id : ContinuousOn id (cap10Values s))
  exact ⟨y,hy,q,hq,fun z hz r hr => hmax (show cap10D z r ∈ cap10Values s from
    ⟨z,hz,r,hr,rfl⟩)⟩

end Selection
