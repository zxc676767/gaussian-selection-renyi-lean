import Fx17Eight

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def fx17samplew0000 : List ℕ := [
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0]

theorem fx17_sub_w0000_0 : fx17WBlock 0 fx17samplew0000 0 = true := by decide +kernel
theorem fx17_sub_w0000_1 : fx17WBlock 0 fx17samplew0000 1 = true := by decide +kernel
theorem fx17_sub_w0000_2 : fx17WBlock 0 fx17samplew0000 2 = true := by decide +kernel
theorem fx17_sub_w0000_3 : fx17WBlock 0 fx17samplew0000 3 = true := by decide +kernel
theorem fx17_sub_w0000_4 : fx17WBlock 0 fx17samplew0000 4 = true := by decide +kernel
theorem fx17_sub_w0000_5 : fx17WBlock 0 fx17samplew0000 5 = true := by decide +kernel
theorem fx17_sub_w0000_6 : fx17WBlock 0 fx17samplew0000 6 = true := by decide +kernel
theorem fx17_sub_w0000_7 : fx17WBlock 0 fx17samplew0000 7 = true := by decide +kernel

theorem fx17_pass_w0000 : fx17WRow 0 fx17samplew0000 = true :=
  fx17_eight (fx17WBlock 0 fx17samplew0000)
    fx17_sub_w0000_0 fx17_sub_w0000_1 fx17_sub_w0000_2 fx17_sub_w0000_3
    fx17_sub_w0000_4 fx17_sub_w0000_5 fx17_sub_w0000_6 fx17_sub_w0000_7

def fx17samplew0001 : List ℕ := [
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,0,0,
  0,0,1,1,
  1,1,2,2,
  3,3,4,5,
  5,6,7,8,
  9,10,10,10,
  10,10,9,8,
  7,5,4,2]

theorem fx17_sub_w0001_0 : fx17WBlock 1 fx17samplew0001 0 = true := by decide +kernel
theorem fx17_sub_w0001_1 : fx17WBlock 1 fx17samplew0001 1 = true := by decide +kernel
theorem fx17_sub_w0001_2 : fx17WBlock 1 fx17samplew0001 2 = true := by decide +kernel
theorem fx17_sub_w0001_3 : fx17WBlock 1 fx17samplew0001 3 = true := by decide +kernel
theorem fx17_sub_w0001_4 : fx17WBlock 1 fx17samplew0001 4 = true := by decide +kernel
theorem fx17_sub_w0001_5 : fx17WBlock 1 fx17samplew0001 5 = true := by decide +kernel
theorem fx17_sub_w0001_6 : fx17WBlock 1 fx17samplew0001 6 = true := by decide +kernel
theorem fx17_sub_w0001_7 : fx17WBlock 1 fx17samplew0001 7 = true := by decide +kernel

theorem fx17_pass_w0001 : fx17WRow 1 fx17samplew0001 = true :=
  fx17_eight (fx17WBlock 1 fx17samplew0001)
    fx17_sub_w0001_0 fx17_sub_w0001_1 fx17_sub_w0001_2 fx17_sub_w0001_3
    fx17_sub_w0001_4 fx17_sub_w0001_5 fx17_sub_w0001_6 fx17_sub_w0001_7

def fx17samplew0002 : List ℕ := [
  2,4,6,9,
  12,15,19,24,
  30,38,48,61,
  77,98,125,160,
  207,268,350,457,
  601,793,1049,1392,
  1852,2467,3291,4392,
  5862,7818,10413,13843,
  18355,24256,31929,41832,
  54517,70622,90874,116074,
  147071,184720,229826,283057,
  344852,415295,493996,579957,
  671458,765973,860137,949781,
  1030048,1095613,1140986,1160897,
  1150738,1107016,1027774,912930,
  764477,586525,385161,168370]

theorem fx17_sub_w0002_0 : fx17WBlock 2 fx17samplew0002 0 = true := by decide +kernel
theorem fx17_sub_w0002_1 : fx17WBlock 2 fx17samplew0002 1 = true := by decide +kernel
theorem fx17_sub_w0002_2 : fx17WBlock 2 fx17samplew0002 2 = true := by decide +kernel
theorem fx17_sub_w0002_3 : fx17WBlock 2 fx17samplew0002 3 = true := by decide +kernel
theorem fx17_sub_w0002_4 : fx17WBlock 2 fx17samplew0002 4 = true := by decide +kernel
theorem fx17_sub_w0002_5 : fx17WBlock 2 fx17samplew0002 5 = true := by decide +kernel
theorem fx17_sub_w0002_6 : fx17WBlock 2 fx17samplew0002 6 = true := by decide +kernel
theorem fx17_sub_w0002_7 : fx17WBlock 2 fx17samplew0002 7 = true := by decide +kernel

theorem fx17_pass_w0002 : fx17WRow 2 fx17samplew0002 = true :=
  fx17_eight (fx17WBlock 2 fx17samplew0002)
    fx17_sub_w0002_0 fx17_sub_w0002_1 fx17_sub_w0002_2 fx17_sub_w0002_3
    fx17_sub_w0002_4 fx17_sub_w0002_5 fx17_sub_w0002_6 fx17_sub_w0002_7

def fx17samplew0003 : List ℕ := [
  169672,401112,647980,919620,
  1227106,1583652,2005439,2512671,
  3130933,3892972,4841017,6029848,
  7530839,9437305,11871572,14994315,
  19016880,24217503,30962591,39734549,
  51167980,66096531,85613067,111146400,
  144558159,188263771,245381601,319913985,
  416963001,542981980,706060703,916237562,
  1185825299,1529728036,1965716034,2514611201,
  3200321537,4049647771,5091772700,6357336084,
  7876999446,9679420003,11788585733,14220517702,
  16979422766,20053477842,23410539965,26994192673,
  30720642227,34477045662,38121863849,41487765910,
  44387452275,46622510127,47995080330,48321730345,
  47448540862,45266084049,41722760725,36834926685,
  30692413238,23458469632,15364129725,6706425473]

theorem fx17_sub_w0003_0 : fx17WBlock 3 fx17samplew0003 0 = true := by decide +kernel
theorem fx17_sub_w0003_1 : fx17WBlock 3 fx17samplew0003 1 = true := by decide +kernel
theorem fx17_sub_w0003_2 : fx17WBlock 3 fx17samplew0003 2 = true := by decide +kernel
theorem fx17_sub_w0003_3 : fx17WBlock 3 fx17samplew0003 3 = true := by decide +kernel
theorem fx17_sub_w0003_4 : fx17WBlock 3 fx17samplew0003 4 = true := by decide +kernel
theorem fx17_sub_w0003_5 : fx17WBlock 3 fx17samplew0003 5 = true := by decide +kernel
theorem fx17_sub_w0003_6 : fx17WBlock 3 fx17samplew0003 6 = true := by decide +kernel
theorem fx17_sub_w0003_7 : fx17WBlock 3 fx17samplew0003 7 = true := by decide +kernel

theorem fx17_pass_w0003 : fx17WRow 3 fx17samplew0003 = true :=
  fx17_eight (fx17WBlock 3 fx17samplew0003)
    fx17_sub_w0003_0 fx17_sub_w0003_1 fx17_sub_w0003_2 fx17_sub_w0003_3
    fx17_sub_w0003_4 fx17_sub_w0003_5 fx17_sub_w0003_6 fx17_sub_w0003_7

end Selection
