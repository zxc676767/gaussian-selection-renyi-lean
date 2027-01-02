import Run18OrderScanBest
import Run18OrderMinResult

/-! At each fixed point the straight-line program evaluates precisely the inner minimum for the specified drop threshold, in linear cost after the interval integrals are available. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {D r s i j : ℕ} {L R : ℕ → ℝ}

def orderscan18Left (n : ℕ) (x : ℝ) (p : ℝ × ℝ) (i : ℕ) :=
  orderarea18I n i p.2 x p.1

def orderscan18Right (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (j : ℕ) :=
  orderarea18I n j p.2 p.1 y

theorem orderscan18_valid (D : ℕ) {z : ℕ × ℕ} :
    z ∈ orderhit18Pairs n (orderdrop18E n D) ↔ z ∈ orderdrop18E n D := by
  refine ⟨fun h => h.1,?_⟩
  rintro ⟨hj,hi,hn,he⟩
  exact ⟨⟨hj,hi,hn,he⟩,hi.ne',⟨hj.trans hi.le,hn⟩,hj,hi.le.trans hn⟩

theorem orderscan18_eval (hd : 0 < D) (hu : D ≤ n-2) (hn : 2 ≤ n)
    (x y : ℝ) (p : ℝ × ℝ) :
    ordermin18F n (orderdrop18E n D) x y p =
      ordersides18P x y p.1 +
        (orderscan18Run (orderscan18Left n x p) (orderscan18Right n y p) D (n-D-2)).best := by
  obtain ⟨ha,hb⟩ := orderscan18_best (orderscan18Left n x p) (orderscan18Right n y p)
    hd (n-D-2)
  rw [show n-D-2+2+D = n by omega] at ha hb
  obtain ⟨i,j,hij,he⟩ := ha
  have hv := (orderscan18_valid D).mpr hij
  have hne : (ordermin18Pairs n (orderdrop18E n D)).Nonempty :=
    ⟨(i,j),ordermin18_mem.mpr hv⟩
  obtain ⟨z,hz,hz',hl⟩ := ordermin18_pair hne x y p
  apply le_antisymm
  · rw [he]
    exact hl (i,j) hv
  rw [hz']
  exact add_le_add le_rfl (hb z.1 z.2 ((orderscan18_valid D).mp hz))

theorem orderscan18_result (hd : 0 < D) (hu : D ≤ n-2) (hn : 2 ≤ n)
    (x y : ℝ) (p : ℝ × ℝ) :
    let L := orderscan18Left n x p
    let R := orderscan18Right n y p
    let code := orderscan18Code L R D (n-D-2)
    ordermin18F n (orderdrop18E n D) x y p =
      ordersides18P x y p.1 + (code.foldl orderscan18Exec ⟨R 2,0,0⟩).best ∧
    code.length ≤ 3*n ∧
    (code.filter orderscan18Add).length = n-D-1 ∧
    (code.filter (fun u => !orderscan18Add u)).length = 2*(n-D-2) := by
  intro L R code
  obtain ⟨hl,ha,hc⟩ := orderscan18_cost L R D (n-D-2)
  refine ⟨orderscan18_eval hd hu hn x y p,hl.trans_le ?_,ha.trans ?_,hc⟩ <;> omega

end Selection
