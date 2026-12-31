import Orbit11Continuous

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} {k l m : ℕ} {D U V A : X → ℝ}

theorem orbit11_joint (hk : 0 < k) (l m : ℕ)
    (hu : ContinuousOn U s) (hc : ContinuousOn D s) (hd : ∀ x ∈ s, 0 ≤ D x)
    (hv : ContinuousOn V s) (hp : ∀ x ∈ s, 0 ≤ V x) :
    ContinuousOn (fun x => orbit11J k l m (U x) (D x) (-(V x*D x))) s := by
  simp only [orbit11F_integral]
  refine continuousOn_of_dominated
    (fun _ _ => (orbit11F_cont _ _ _ _ _ _).aestronglyMeasurable)
    (fun x hx => ae_of_all _ (orbit11F_dom hk l m (U x) (hp x hx) (hd x hx)))
    (integrable_gaussianPDFReal 0 1) (ae_of_all _ (fun t => ?_))
  have hΦ : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    fun t => (gaussianPhi_deriv t).continuousAt
  have h₁ : ContinuousOn (fun x => t - V x*D x) s := continuousOn_const.sub (hv.mul hc)
  have h₂ : ContinuousOn (fun x => t - V x*D x + U x*D x) s := h₁.add (hu.mul hc)
  have h₃ : ContinuousOn (fun x => t - V x*D x + D x) s := h₁.add hc
  exact ((((hΦ.comp_continuousOn h₁).pow k).mul ((hΦ.comp_continuousOn h₂).pow l)).mul
    ((hΦ.comp_continuousOn h₃).pow m)).mul continuousOn_const

theorem orbit11_scores_joint (hk : 0 < k) (l m : ℕ)
    (hu : ContinuousOn U s) (hp : ∀ x ∈ s, 0 ≤ U x)
    (hc : ContinuousOn D s) (hd : ∀ x ∈ s, 0 ≤ D x) :
    ContinuousOn (fun x => orbit11A k l m (U x) (D x)) s ∧
    ContinuousOn (fun x => orbit11B k l m (U x) (D x)) s ∧
    ContinuousOn (fun x => orbit11C k l m (U x) (D x)) s := by
  refine ⟨?_,orbit11_joint hk l m hu hc hd hu hp,?_⟩
  · simpa only [orbit11A,zero_mul,neg_zero] using
      orbit11_joint (V := fun _ => 0) hk l m hu hc hd continuousOn_const (fun _ _ => le_rfl)
  simpa only [orbit11C,one_mul] using
    orbit11_joint (V := fun _ => 1) hk l m hu hc hd continuousOn_const (fun _ _ => zero_le_one)

theorem orbit11_power_joint (hk : 0 < k) (l m : ℕ)
    (hu : ContinuousOn U s) (hp : ∀ x ∈ s, 0 ≤ U x)
    (ha : ContinuousOn A s) (ha' : ∀ x ∈ s, 1 < A x) {d : ℝ} (hd : 0 ≤ d) :
    ContinuousOn (fun x => orbit11Power k l m (A x) (U x) d) s := by
  obtain ⟨h₁,h₂,h₃⟩ := orbit11_scores_joint (D := fun _ => d) hk l m hu hp
    continuousOn_const (fun _ _ => hd)
  have hpos (x : X) (hx : x ∈ s) := zero_lt_one.trans (ha' x hx)
  exact ((continuousOn_const.mul (h₁.rpow ha (fun x hx => Or.inr (hpos x hx)))).add
    (continuousOn_const.mul (h₂.rpow ha (fun x hx => Or.inr (hpos x hx))))).add
    (continuousOn_const.mul (h₃.rpow ha (fun x hx => Or.inr (hpos x hx))))

end Selection
