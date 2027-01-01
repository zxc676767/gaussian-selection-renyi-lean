import Bind17Code
import Fx17CheckW000
import Fx17CheckW001
import Fx17CheckW002
import Fx17CheckW003
import Fx17CheckW004
import Fx17CheckW005
import Fx17CheckW006

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind17_weight_rows : Fx17Weights bind17W := by
  intro k hk
  interval_cases k
  · exact fx17_pass_w0000
  · exact fx17_pass_w0001
  · exact fx17_pass_w0002
  · exact fx17_pass_w0003
  · exact fx17_pass_w0004
  · exact fx17_pass_w0005
  · exact fx17_pass_w0006
  · exact fx17_pass_w0007
  · exact fx17_pass_w0008
  · exact fx17_pass_w0009
  · exact fx17_pass_w0010
  · exact fx17_pass_w0011
  · exact fx17_pass_w0012
  · exact fx17_pass_w0013
  · exact fx17_pass_w0014
  · exact fx17_pass_w0015
  · exact fx17_pass_w0016
  · exact fx17_pass_w0017
  · exact fx17_pass_w0018
  · exact fx17_pass_w0019
  · exact fx17_pass_w0020
  · exact fx17_pass_w0021
  · exact fx17_pass_w0022
  · exact fx17_pass_w0023
  · exact fx17_pass_w0024
  · exact fx17_pass_w0025
  · exact fx17_pass_w0026
  · exact fx17_pass_w0027

end Selection
