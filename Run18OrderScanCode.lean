import Run18OrderDropSize

/-! The pair test as a straight-line program. Each instruction performs one addition or one comparison of real costs. List indices are fixed by the dimension and threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {D r s i j : ℕ} {L R : ℕ → ℝ}

inductive OrderScan18Op where
  | seed (left : ℝ)
  | lower (right : ℝ)
  | plus (left : ℝ)
  | keep

structure OrderScan18State where
  running : ℝ
  best : ℝ
  temp : ℝ

def orderscan18Exec (s : OrderScan18State) : OrderScan18Op → OrderScan18State
  | .seed l => {s with best := l + s.running}
  | .lower r => {s with running := min s.running r}
  | .plus l => {s with temp := l + s.running}
  | .keep => {s with best := min s.best s.temp}

def orderscan18Code (L R : ℕ → ℝ) (D : ℕ) : ℕ → List OrderScan18Op
  | 0 => [.seed (L (2+D))]
  | k+1 => orderscan18Code L R D k ++
      [.lower (R (k+3)),.plus (L (k+3+D)),.keep]

def orderscan18Run (L R : ℕ → ℝ) (D k : ℕ) :=
  (orderscan18Code L R D k).foldl orderscan18Exec ⟨R 2,0,0⟩

def orderscan18Add : OrderScan18Op → Bool
  | .seed _ | .plus _ => true
  | _ => false

theorem orderscan18_cost (L R : ℕ → ℝ) (D k : ℕ) :
    (orderscan18Code L R D k).length = 3*k+1 ∧
    ((orderscan18Code L R D k).filter orderscan18Add).length = k+1 ∧
    ((orderscan18Code L R D k).filter (fun u => !orderscan18Add u)).length = 2*k := by
  induction k with
  | zero => simp [orderscan18Code,orderscan18Add]
  | succ k ih =>
    rw [orderscan18Code]
    simp only [List.filter_append,List.length_append,ih.1,ih.2.1,ih.2.2]
    simp [orderscan18Add]
    omega

theorem orderscan18_step (L R : ℕ → ℝ) (D k : ℕ) :
    (orderscan18Run L R D (k+1)).running = min (orderscan18Run L R D k).running (R (k+3)) ∧
    (orderscan18Run L R D (k+1)).best =
      min (orderscan18Run L R D k).best
        (L (k+3+D) + (orderscan18Run L R D (k+1)).running) := by
  simp [orderscan18Run,orderscan18Code,List.foldl_append,orderscan18Exec]

end Selection
