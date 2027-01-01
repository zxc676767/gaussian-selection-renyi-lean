import Bind17Code

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind17_group (k : ℕ)
    (h1 : fx17Row (16*k+1) (bind17A (16*k+1)) = true)
    (h2 : fx17Row (16*k+2) (bind17A (16*k+2)) = true)
    (h3 : fx17Row (16*k+3) (bind17A (16*k+3)) = true)
    (h5 : fx17Row (16*k+5) (bind17A (16*k+5)) = true)
    (h6 : fx17Row (16*k+6) (bind17A (16*k+6)) = true)
    (h7 : fx17Row (16*k+7) (bind17A (16*k+7)) = true)
    (h9 : fx17Row (16*k+9) (bind17A (16*k+9)) = true)
    (h10 : fx17Row (16*k+10) (bind17A (16*k+10)) = true)
    (h11 : fx17Row (16*k+11) (bind17A (16*k+11)) = true)
    (h13 : fx17Row (16*k+13) (bind17A (16*k+13)) = true)
    (h14 : fx17Row (16*k+14) (bind17A (16*k+14)) = true)
    (h15 : fx17Row (16*k+15) (bind17A (16*k+15)) = true)
    (t : ℕ) (ht : t < 16) (hm : (16*k+t)%4 ≠ 0) :
    fx17Row (16*k+t) (bind17A (16*k+t)) = true := by
  interval_cases t
  · omega
  · exact h1
  · exact h2
  · exact h3
  · omega
  · exact h5
  · exact h6
  · exact h7
  · omega
  · exact h9
  · exact h10
  · exact h11
  · omega
  · exact h13
  · exact h14
  · exact h15

end Selection
