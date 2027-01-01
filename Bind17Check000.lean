import Bind17Code
import Chunk17Vector
import Word17Page000

noncomputable section
namespace Selection
set_option exponentiation.threshold 2048
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def bind17_x_000Op := chunk17L word17xData000 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 0))

theorem bind17_x_000_part0 : chunk17Seven bind17_x_000Op 0 = true := by decide +kernel
theorem bind17_x_000_part1 : chunk17Seven bind17_x_000Op 1 = true := by decide +kernel
theorem bind17_x_000_part2 : chunk17Seven bind17_x_000Op 2 = true := by decide +kernel
theorem bind17_x_000_part3 : chunk17Seven bind17_x_000Op 3 = true := by decide +kernel

theorem bind17_x_000 : word17xData000 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 0)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_000_part0 bind17_x_000_part1 bind17_x_000_part2 bind17_x_000_part3)

def bind17_x_001Op := chunk17L word17xData001 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 1))

theorem bind17_x_001_part0 : chunk17Seven bind17_x_001Op 0 = true := by decide +kernel
theorem bind17_x_001_part1 : chunk17Seven bind17_x_001Op 1 = true := by decide +kernel
theorem bind17_x_001_part2 : chunk17Seven bind17_x_001Op 2 = true := by decide +kernel
theorem bind17_x_001_part3 : chunk17Seven bind17_x_001Op 3 = true := by decide +kernel

theorem bind17_x_001 : word17xData001 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 1)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_001_part0 bind17_x_001_part1 bind17_x_001_part2 bind17_x_001_part3)

def bind17_x_002Op := chunk17L word17xData002 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 2))

theorem bind17_x_002_part0 : chunk17Seven bind17_x_002Op 0 = true := by decide +kernel
theorem bind17_x_002_part1 : chunk17Seven bind17_x_002Op 1 = true := by decide +kernel
theorem bind17_x_002_part2 : chunk17Seven bind17_x_002Op 2 = true := by decide +kernel
theorem bind17_x_002_part3 : chunk17Seven bind17_x_002Op 3 = true := by decide +kernel

theorem bind17_x_002 : word17xData002 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 2)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_002_part0 bind17_x_002_part1 bind17_x_002_part2 bind17_x_002_part3)

def bind17_x_003Op := chunk17L word17xData003 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 3))

theorem bind17_x_003_part0 : chunk17Seven bind17_x_003Op 0 = true := by decide +kernel
theorem bind17_x_003_part1 : chunk17Seven bind17_x_003Op 1 = true := by decide +kernel
theorem bind17_x_003_part2 : chunk17Seven bind17_x_003Op 2 = true := by decide +kernel
theorem bind17_x_003_part3 : chunk17Seven bind17_x_003Op 3 = true := by decide +kernel

theorem bind17_x_003 : word17xData003 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 3)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_003_part0 bind17_x_003_part1 bind17_x_003_part2 bind17_x_003_part3)

def bind17_x_004Op := chunk17L word17xData004 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 4))

theorem bind17_x_004_part0 : chunk17Seven bind17_x_004Op 0 = true := by decide +kernel
theorem bind17_x_004_part1 : chunk17Seven bind17_x_004Op 1 = true := by decide +kernel
theorem bind17_x_004_part2 : chunk17Seven bind17_x_004Op 2 = true := by decide +kernel
theorem bind17_x_004_part3 : chunk17Seven bind17_x_004Op 3 = true := by decide +kernel

theorem bind17_x_004 : word17xData004 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 4)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_004_part0 bind17_x_004_part1 bind17_x_004_part2 bind17_x_004_part3)

def bind17_x_005Op := chunk17L word17xData005 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 5))

theorem bind17_x_005_part0 : chunk17Seven bind17_x_005Op 0 = true := by decide +kernel
theorem bind17_x_005_part1 : chunk17Seven bind17_x_005Op 1 = true := by decide +kernel
theorem bind17_x_005_part2 : chunk17Seven bind17_x_005Op 2 = true := by decide +kernel
theorem bind17_x_005_part3 : chunk17Seven bind17_x_005Op 3 = true := by decide +kernel

theorem bind17_x_005 : word17xData005 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 5)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_005_part0 bind17_x_005_part1 bind17_x_005_part2 bind17_x_005_part3)

def bind17_x_006Op := chunk17L word17xData006 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 6))

theorem bind17_x_006_part0 : chunk17Seven bind17_x_006Op 0 = true := by decide +kernel
theorem bind17_x_006_part1 : chunk17Seven bind17_x_006Op 1 = true := by decide +kernel
theorem bind17_x_006_part2 : chunk17Seven bind17_x_006Op 2 = true := by decide +kernel
theorem bind17_x_006_part3 : chunk17Seven bind17_x_006Op 3 = true := by decide +kernel

theorem bind17_x_006 : word17xData006 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 6)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_006_part0 bind17_x_006_part1 bind17_x_006_part2 bind17_x_006_part3)

def bind17_x_007Op := chunk17L word17xData007 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 7))

theorem bind17_x_007_part0 : chunk17Seven bind17_x_007Op 0 = true := by decide +kernel
theorem bind17_x_007_part1 : chunk17Seven bind17_x_007Op 1 = true := by decide +kernel
theorem bind17_x_007_part2 : chunk17Seven bind17_x_007Op 2 = true := by decide +kernel
theorem bind17_x_007_part3 : chunk17Seven bind17_x_007Op 3 = true := by decide +kernel

theorem bind17_x_007 : word17xData007 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 7)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_007_part0 bind17_x_007_part1 bind17_x_007_part2 bind17_x_007_part3)

def bind17_x_008Op := chunk17L word17xData008 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 8))

theorem bind17_x_008_part0 : chunk17Seven bind17_x_008Op 0 = true := by decide +kernel
theorem bind17_x_008_part1 : chunk17Seven bind17_x_008Op 1 = true := by decide +kernel
theorem bind17_x_008_part2 : chunk17Seven bind17_x_008Op 2 = true := by decide +kernel
theorem bind17_x_008_part3 : chunk17Seven bind17_x_008Op 3 = true := by decide +kernel

theorem bind17_x_008 : word17xData008 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 8)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_008_part0 bind17_x_008_part1 bind17_x_008_part2 bind17_x_008_part3)

def bind17_x_009Op := chunk17L word17xData009 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 9))

theorem bind17_x_009_part0 : chunk17Seven bind17_x_009Op 0 = true := by decide +kernel
theorem bind17_x_009_part1 : chunk17Seven bind17_x_009Op 1 = true := by decide +kernel
theorem bind17_x_009_part2 : chunk17Seven bind17_x_009Op 2 = true := by decide +kernel
theorem bind17_x_009_part3 : chunk17Seven bind17_x_009Op 3 = true := by decide +kernel

theorem bind17_x_009 : word17xData009 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 9)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_009_part0 bind17_x_009_part1 bind17_x_009_part2 bind17_x_009_part3)

def bind17_x_010Op := chunk17L word17xData010 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 10))

theorem bind17_x_010_part0 : chunk17Seven bind17_x_010Op 0 = true := by decide +kernel
theorem bind17_x_010_part1 : chunk17Seven bind17_x_010Op 1 = true := by decide +kernel
theorem bind17_x_010_part2 : chunk17Seven bind17_x_010Op 2 = true := by decide +kernel
theorem bind17_x_010_part3 : chunk17Seven bind17_x_010Op 3 = true := by decide +kernel

theorem bind17_x_010 : word17xData010 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 10)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_010_part0 bind17_x_010_part1 bind17_x_010_part2 bind17_x_010_part3)

def bind17_x_011Op := chunk17L word17xData011 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 11))

theorem bind17_x_011_part0 : chunk17Seven bind17_x_011Op 0 = true := by decide +kernel
theorem bind17_x_011_part1 : chunk17Seven bind17_x_011Op 1 = true := by decide +kernel
theorem bind17_x_011_part2 : chunk17Seven bind17_x_011Op 2 = true := by decide +kernel
theorem bind17_x_011_part3 : chunk17Seven bind17_x_011Op 3 = true := by decide +kernel

theorem bind17_x_011 : word17xData011 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 11)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_011_part0 bind17_x_011_part1 bind17_x_011_part2 bind17_x_011_part3)

def bind17_x_012Op := chunk17L word17xData012 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 12))

theorem bind17_x_012_part0 : chunk17Seven bind17_x_012Op 0 = true := by decide +kernel
theorem bind17_x_012_part1 : chunk17Seven bind17_x_012Op 1 = true := by decide +kernel
theorem bind17_x_012_part2 : chunk17Seven bind17_x_012Op 2 = true := by decide +kernel
theorem bind17_x_012_part3 : chunk17Seven bind17_x_012Op 3 = true := by decide +kernel

theorem bind17_x_012 : word17xData012 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 12)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_012_part0 bind17_x_012_part1 bind17_x_012_part2 bind17_x_012_part3)

def bind17_x_013Op := chunk17L word17xData013 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 13))

theorem bind17_x_013_part0 : chunk17Seven bind17_x_013Op 0 = true := by decide +kernel
theorem bind17_x_013_part1 : chunk17Seven bind17_x_013Op 1 = true := by decide +kernel
theorem bind17_x_013_part2 : chunk17Seven bind17_x_013Op 2 = true := by decide +kernel
theorem bind17_x_013_part3 : chunk17Seven bind17_x_013Op 3 = true := by decide +kernel

theorem bind17_x_013 : word17xData013 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 13)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_013_part0 bind17_x_013_part1 bind17_x_013_part2 bind17_x_013_part3)

def bind17_x_014Op := chunk17L word17xData014 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 14))

theorem bind17_x_014_part0 : chunk17Seven bind17_x_014Op 0 = true := by decide +kernel
theorem bind17_x_014_part1 : chunk17Seven bind17_x_014Op 1 = true := by decide +kernel
theorem bind17_x_014_part2 : chunk17Seven bind17_x_014Op 2 = true := by decide +kernel
theorem bind17_x_014_part3 : chunk17Seven bind17_x_014Op 3 = true := by decide +kernel

theorem bind17_x_014 : word17xData014 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 14)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_014_part0 bind17_x_014_part1 bind17_x_014_part2 bind17_x_014_part3)

def bind17_x_015Op := chunk17L word17xData015 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 15))

theorem bind17_x_015_part0 : chunk17Seven bind17_x_015Op 0 = true := by decide +kernel
theorem bind17_x_015_part1 : chunk17Seven bind17_x_015Op 1 = true := by decide +kernel
theorem bind17_x_015_part2 : chunk17Seven bind17_x_015Op 2 = true := by decide +kernel
theorem bind17_x_015_part3 : chunk17Seven bind17_x_015Op 3 = true := by decide +kernel

theorem bind17_x_015 : word17xData015 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 15)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_015_part0 bind17_x_015_part1 bind17_x_015_part2 bind17_x_015_part3)

def bind17_x_016Op := chunk17L word17xData016 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 16))

theorem bind17_x_016_part0 : chunk17Seven bind17_x_016Op 0 = true := by decide +kernel
theorem bind17_x_016_part1 : chunk17Seven bind17_x_016Op 1 = true := by decide +kernel
theorem bind17_x_016_part2 : chunk17Seven bind17_x_016Op 2 = true := by decide +kernel
theorem bind17_x_016_part3 : chunk17Seven bind17_x_016Op 3 = true := by decide +kernel

theorem bind17_x_016 : word17xData016 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 16)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_016_part0 bind17_x_016_part1 bind17_x_016_part2 bind17_x_016_part3)

def bind17_x_017Op := chunk17L word17xData017 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 17))

theorem bind17_x_017_part0 : chunk17Seven bind17_x_017Op 0 = true := by decide +kernel
theorem bind17_x_017_part1 : chunk17Seven bind17_x_017Op 1 = true := by decide +kernel
theorem bind17_x_017_part2 : chunk17Seven bind17_x_017Op 2 = true := by decide +kernel
theorem bind17_x_017_part3 : chunk17Seven bind17_x_017Op 3 = true := by decide +kernel

theorem bind17_x_017 : word17xData017 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 17)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_017_part0 bind17_x_017_part1 bind17_x_017_part2 bind17_x_017_part3)

def bind17_x_018Op := chunk17L word17xData018 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 18))

theorem bind17_x_018_part0 : chunk17Seven bind17_x_018Op 0 = true := by decide +kernel
theorem bind17_x_018_part1 : chunk17Seven bind17_x_018Op 1 = true := by decide +kernel
theorem bind17_x_018_part2 : chunk17Seven bind17_x_018Op 2 = true := by decide +kernel
theorem bind17_x_018_part3 : chunk17Seven bind17_x_018Op 3 = true := by decide +kernel

theorem bind17_x_018 : word17xData018 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 18)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_018_part0 bind17_x_018_part1 bind17_x_018_part2 bind17_x_018_part3)

def bind17_x_019Op := chunk17L word17xData019 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 19))

theorem bind17_x_019_part0 : chunk17Seven bind17_x_019Op 0 = true := by decide +kernel
theorem bind17_x_019_part1 : chunk17Seven bind17_x_019Op 1 = true := by decide +kernel
theorem bind17_x_019_part2 : chunk17Seven bind17_x_019Op 2 = true := by decide +kernel
theorem bind17_x_019_part3 : chunk17Seven bind17_x_019Op 3 = true := by decide +kernel

theorem bind17_x_019 : word17xData019 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 19)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_019_part0 bind17_x_019_part1 bind17_x_019_part2 bind17_x_019_part3)

def bind17_x_020Op := chunk17L word17xData020 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 20))

theorem bind17_x_020_part0 : chunk17Seven bind17_x_020Op 0 = true := by decide +kernel
theorem bind17_x_020_part1 : chunk17Seven bind17_x_020Op 1 = true := by decide +kernel
theorem bind17_x_020_part2 : chunk17Seven bind17_x_020Op 2 = true := by decide +kernel
theorem bind17_x_020_part3 : chunk17Seven bind17_x_020Op 3 = true := by decide +kernel

theorem bind17_x_020 : word17xData020 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 20)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_020_part0 bind17_x_020_part1 bind17_x_020_part2 bind17_x_020_part3)

def bind17_x_021Op := chunk17L word17xData021 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 21))

theorem bind17_x_021_part0 : chunk17Seven bind17_x_021Op 0 = true := by decide +kernel
theorem bind17_x_021_part1 : chunk17Seven bind17_x_021Op 1 = true := by decide +kernel
theorem bind17_x_021_part2 : chunk17Seven bind17_x_021Op 2 = true := by decide +kernel
theorem bind17_x_021_part3 : chunk17Seven bind17_x_021Op 3 = true := by decide +kernel

theorem bind17_x_021 : word17xData021 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 21)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_021_part0 bind17_x_021_part1 bind17_x_021_part2 bind17_x_021_part3)

def bind17_x_022Op := chunk17L word17xData022 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 22))

theorem bind17_x_022_part0 : chunk17Seven bind17_x_022Op 0 = true := by decide +kernel
theorem bind17_x_022_part1 : chunk17Seven bind17_x_022Op 1 = true := by decide +kernel
theorem bind17_x_022_part2 : chunk17Seven bind17_x_022Op 2 = true := by decide +kernel
theorem bind17_x_022_part3 : chunk17Seven bind17_x_022Op 3 = true := by decide +kernel

theorem bind17_x_022 : word17xData022 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 22)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_022_part0 bind17_x_022_part1 bind17_x_022_part2 bind17_x_022_part3)

def bind17_x_023Op := chunk17L word17xData023 (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 23))

theorem bind17_x_023_part0 : chunk17Seven bind17_x_023Op 0 = true := by decide +kernel
theorem bind17_x_023_part1 : chunk17Seven bind17_x_023Op 1 = true := by decide +kernel
theorem bind17_x_023_part2 : chunk17Seven bind17_x_023Op 2 = true := by decide +kernel
theorem bind17_x_023_part3 : chunk17Seven bind17_x_023Op 3 = true := by decide +kernel

theorem bind17_x_023 : word17xData023 =
    pack17Left (fx17Read bind17W) (fx17Filled bind17A (dot17Shift 23)) :=
  chunk17_left (by decide +kernel)
    (chunk17_join bind17_x_023_part0 bind17_x_023_part1 bind17_x_023_part2 bind17_x_023_part3)


end Selection
