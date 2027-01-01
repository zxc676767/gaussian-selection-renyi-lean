import Bind17Group
import Fx17Check000
import Fx17Check001
import Fx17Check002
import Fx17Check003
import Fx17Check004
import Fx17Check005
import Fx17Check006
import Fx17Check007
import Fx17Check008
import Fx17Check009
import Fx17Check010
import Fx17Check011
import Fx17Check012
import Fx17Check013
import Fx17Check014
import Fx17Check015
import Fx17Check016
import Fx17Check017
import Fx17Check018
import Fx17Check019
import Fx17Check020
import Fx17Check021
import Fx17Check022
import Fx17Check023
import Fx17Check024
import Fx17Check025
import Fx17Check026
import Fx17Check027
import Fx17Check028
import Fx17Check029
import Fx17Check030
import Fx17Check031
import Fx17Check032
import Fx17Check033
import Fx17Check034
import Fx17Check035
import Fx17Check036
import Fx17Check037
import Fx17Check038
import Fx17Check039
import Fx17Check040
import Fx17Check041
import Fx17Check042
import Fx17Check043
import Fx17Check044
import Fx17Check045
import Fx17Check046
import Fx17Check047
import Fx17Check048
import Fx17Check049
import Fx17Check050
import Fx17Check051
import Fx17Check052
import Fx17Check053
import Fx17Check054
import Fx17Check055
import Fx17Check056
import Fx17Check057
import Fx17Check058
import Fx17Check059
import Fx17Check060
import Fx17Check061
import Fx17Check062
import Fx17Check063
import Fx17Check064
import Fx17Check065
import Fx17Check066
import Fx17Check067
import Fx17Check068
import Fx17Check069
import Fx17Check070
import Fx17Check071
import Fx17Check072
import Fx17Check073
import Fx17Check074
import Fx17Check075
import Fx17Check076
import Fx17Check077
import Fx17Check078
import Fx17Check079
import Fx17Check080
import Fx17Check081
import Fx17Check082
import Fx17Check083
import Fx17Check084
import Fx17Check085
import Fx17Check086
import Fx17Check087
import Fx17Check088
import Fx17Check089
import Fx17Check090
import Fx17Check091
import Fx17Check092
import Fx17Check093
import Fx17Check094
import Fx17Check095
import Fx17Check096
import Fx17Check097
import Fx17Check098
import Fx17Check099
import Fx17Check100
import Fx17Check101
import Fx17Check102
import Fx17Check103
import Fx17Check104
import Fx17Check105
import Fx17Check106
import Fx17Check107
import Fx17Check108
import Fx17Check109
import Fx17Check110
import Fx17Check111
import Fx17Check112
import Fx17Check113
import Fx17Check114
import Fx17Check115
import Fx17Check116
import Fx17Check117
import Fx17Check118
import Fx17Check119
import Fx17Check120
import Fx17Check121
import Fx17Check122
import Fx17Check123
import Fx17Check124
import Fx17Check125
import Fx17Check126
import Fx17Check127
import Fx17Check128
import Fx17Check129
import Fx17Check130
import Fx17Check131
import Fx17Check132
import Fx17Check133
import Fx17Check134
import Fx17Check135
import Fx17Check136
import Fx17Check137
import Fx17Check138
import Fx17Check139
import Fx17Check140
import Fx17Check141
import Fx17Check142
import Fx17Check143
import Fx17Check144
import Fx17Check145
import Fx17Check146
import Fx17Check147
import Fx17Check148
import Fx17Check149
import Fx17Check150
import Fx17Check151
import Fx17Check152
import Fx17Check153
import Fx17Check154
import Fx17Check155
import Fx17Check156
import Fx17Check157
import Fx17Check158
import Fx17Check159
import Fx17Check160
import Fx17Check161

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind17_table_rows : Fx17Tables bind17A := by
  have h : ∀ k < 162, ∀ t < 16, (16*k+t)%4 ≠ 0 →
      fx17Row (16*k+t) (bind17A (16*k+t)) = true := by
    intro k hk
    interval_cases k
    · exact bind17_group 0
        fx17_pass_0001 fx17_pass_0002 fx17_pass_0003 fx17_pass_0005
        fx17_pass_0006 fx17_pass_0007 fx17_pass_0009 fx17_pass_0010
        fx17_pass_0011 fx17_pass_0013 fx17_pass_0014 fx17_pass_0015
    · exact bind17_group 1
        fx17_pass_0017 fx17_pass_0018 fx17_pass_0019 fx17_pass_0021
        fx17_pass_0022 fx17_pass_0023 fx17_pass_0025 fx17_pass_0026
        fx17_pass_0027 fx17_pass_0029 fx17_pass_0030 fx17_pass_0031
    · exact bind17_group 2
        fx17_pass_0033 fx17_pass_0034 fx17_pass_0035 fx17_pass_0037
        fx17_pass_0038 fx17_pass_0039 fx17_pass_0041 fx17_pass_0042
        fx17_pass_0043 fx17_pass_0045 fx17_pass_0046 fx17_pass_0047
    · exact bind17_group 3
        fx17_pass_0049 fx17_pass_0050 fx17_pass_0051 fx17_pass_0053
        fx17_pass_0054 fx17_pass_0055 fx17_pass_0057 fx17_pass_0058
        fx17_pass_0059 fx17_pass_0061 fx17_pass_0062 fx17_pass_0063
    · exact bind17_group 4
        fx17_pass_0065 fx17_pass_0066 fx17_pass_0067 fx17_pass_0069
        fx17_pass_0070 fx17_pass_0071 fx17_pass_0073 fx17_pass_0074
        fx17_pass_0075 fx17_pass_0077 fx17_pass_0078 fx17_pass_0079
    · exact bind17_group 5
        fx17_pass_0081 fx17_pass_0082 fx17_pass_0083 fx17_pass_0085
        fx17_pass_0086 fx17_pass_0087 fx17_pass_0089 fx17_pass_0090
        fx17_pass_0091 fx17_pass_0093 fx17_pass_0094 fx17_pass_0095
    · exact bind17_group 6
        fx17_pass_0097 fx17_pass_0098 fx17_pass_0099 fx17_pass_0101
        fx17_pass_0102 fx17_pass_0103 fx17_pass_0105 fx17_pass_0106
        fx17_pass_0107 fx17_pass_0109 fx17_pass_0110 fx17_pass_0111
    · exact bind17_group 7
        fx17_pass_0113 fx17_pass_0114 fx17_pass_0115 fx17_pass_0117
        fx17_pass_0118 fx17_pass_0119 fx17_pass_0121 fx17_pass_0122
        fx17_pass_0123 fx17_pass_0125 fx17_pass_0126 fx17_pass_0127
    · exact bind17_group 8
        fx17_pass_0129 fx17_pass_0130 fx17_pass_0131 fx17_pass_0133
        fx17_pass_0134 fx17_pass_0135 fx17_pass_0137 fx17_pass_0138
        fx17_pass_0139 fx17_pass_0141 fx17_pass_0142 fx17_pass_0143
    · exact bind17_group 9
        fx17_pass_0145 fx17_pass_0146 fx17_pass_0147 fx17_pass_0149
        fx17_pass_0150 fx17_pass_0151 fx17_pass_0153 fx17_pass_0154
        fx17_pass_0155 fx17_pass_0157 fx17_pass_0158 fx17_pass_0159
    · exact bind17_group 10
        fx17_pass_0161 fx17_pass_0162 fx17_pass_0163 fx17_pass_0165
        fx17_pass_0166 fx17_pass_0167 fx17_pass_0169 fx17_pass_0170
        fx17_pass_0171 fx17_pass_0173 fx17_pass_0174 fx17_pass_0175
    · exact bind17_group 11
        fx17_pass_0177 fx17_pass_0178 fx17_pass_0179 fx17_pass_0181
        fx17_pass_0182 fx17_pass_0183 fx17_pass_0185 fx17_pass_0186
        fx17_pass_0187 fx17_pass_0189 fx17_pass_0190 fx17_pass_0191
    · exact bind17_group 12
        fx17_pass_0193 fx17_pass_0194 fx17_pass_0195 fx17_pass_0197
        fx17_pass_0198 fx17_pass_0199 fx17_pass_0201 fx17_pass_0202
        fx17_pass_0203 fx17_pass_0205 fx17_pass_0206 fx17_pass_0207
    · exact bind17_group 13
        fx17_pass_0209 fx17_pass_0210 fx17_pass_0211 fx17_pass_0213
        fx17_pass_0214 fx17_pass_0215 fx17_pass_0217 fx17_pass_0218
        fx17_pass_0219 fx17_pass_0221 fx17_pass_0222 fx17_pass_0223
    · exact bind17_group 14
        fx17_pass_0225 fx17_pass_0226 fx17_pass_0227 fx17_pass_0229
        fx17_pass_0230 fx17_pass_0231 fx17_pass_0233 fx17_pass_0234
        fx17_pass_0235 fx17_pass_0237 fx17_pass_0238 fx17_pass_0239
    · exact bind17_group 15
        fx17_pass_0241 fx17_pass_0242 fx17_pass_0243 fx17_pass_0245
        fx17_pass_0246 fx17_pass_0247 fx17_pass_0249 fx17_pass_0250
        fx17_pass_0251 fx17_pass_0253 fx17_pass_0254 fx17_pass_0255
    · exact bind17_group 16
        fx17_pass_0257 fx17_pass_0258 fx17_pass_0259 fx17_pass_0261
        fx17_pass_0262 fx17_pass_0263 fx17_pass_0265 fx17_pass_0266
        fx17_pass_0267 fx17_pass_0269 fx17_pass_0270 fx17_pass_0271
    · exact bind17_group 17
        fx17_pass_0273 fx17_pass_0274 fx17_pass_0275 fx17_pass_0277
        fx17_pass_0278 fx17_pass_0279 fx17_pass_0281 fx17_pass_0282
        fx17_pass_0283 fx17_pass_0285 fx17_pass_0286 fx17_pass_0287
    · exact bind17_group 18
        fx17_pass_0289 fx17_pass_0290 fx17_pass_0291 fx17_pass_0293
        fx17_pass_0294 fx17_pass_0295 fx17_pass_0297 fx17_pass_0298
        fx17_pass_0299 fx17_pass_0301 fx17_pass_0302 fx17_pass_0303
    · exact bind17_group 19
        fx17_pass_0305 fx17_pass_0306 fx17_pass_0307 fx17_pass_0309
        fx17_pass_0310 fx17_pass_0311 fx17_pass_0313 fx17_pass_0314
        fx17_pass_0315 fx17_pass_0317 fx17_pass_0318 fx17_pass_0319
    · exact bind17_group 20
        fx17_pass_0321 fx17_pass_0322 fx17_pass_0323 fx17_pass_0325
        fx17_pass_0326 fx17_pass_0327 fx17_pass_0329 fx17_pass_0330
        fx17_pass_0331 fx17_pass_0333 fx17_pass_0334 fx17_pass_0335
    · exact bind17_group 21
        fx17_pass_0337 fx17_pass_0338 fx17_pass_0339 fx17_pass_0341
        fx17_pass_0342 fx17_pass_0343 fx17_pass_0345 fx17_pass_0346
        fx17_pass_0347 fx17_pass_0349 fx17_pass_0350 fx17_pass_0351
    · exact bind17_group 22
        fx17_pass_0353 fx17_pass_0354 fx17_pass_0355 fx17_pass_0357
        fx17_pass_0358 fx17_pass_0359 fx17_pass_0361 fx17_pass_0362
        fx17_pass_0363 fx17_pass_0365 fx17_pass_0366 fx17_pass_0367
    · exact bind17_group 23
        fx17_pass_0369 fx17_pass_0370 fx17_pass_0371 fx17_pass_0373
        fx17_pass_0374 fx17_pass_0375 fx17_pass_0377 fx17_pass_0378
        fx17_pass_0379 fx17_pass_0381 fx17_pass_0382 fx17_pass_0383
    · exact bind17_group 24
        fx17_pass_0385 fx17_pass_0386 fx17_pass_0387 fx17_pass_0389
        fx17_pass_0390 fx17_pass_0391 fx17_pass_0393 fx17_pass_0394
        fx17_pass_0395 fx17_pass_0397 fx17_pass_0398 fx17_pass_0399
    · exact bind17_group 25
        fx17_pass_0401 fx17_pass_0402 fx17_pass_0403 fx17_pass_0405
        fx17_pass_0406 fx17_pass_0407 fx17_pass_0409 fx17_pass_0410
        fx17_pass_0411 fx17_pass_0413 fx17_pass_0414 fx17_pass_0415
    · exact bind17_group 26
        fx17_pass_0417 fx17_pass_0418 fx17_pass_0419 fx17_pass_0421
        fx17_pass_0422 fx17_pass_0423 fx17_pass_0425 fx17_pass_0426
        fx17_pass_0427 fx17_pass_0429 fx17_pass_0430 fx17_pass_0431
    · exact bind17_group 27
        fx17_pass_0433 fx17_pass_0434 fx17_pass_0435 fx17_pass_0437
        fx17_pass_0438 fx17_pass_0439 fx17_pass_0441 fx17_pass_0442
        fx17_pass_0443 fx17_pass_0445 fx17_pass_0446 fx17_pass_0447
    · exact bind17_group 28
        fx17_pass_0449 fx17_pass_0450 fx17_pass_0451 fx17_pass_0453
        fx17_pass_0454 fx17_pass_0455 fx17_pass_0457 fx17_pass_0458
        fx17_pass_0459 fx17_pass_0461 fx17_pass_0462 fx17_pass_0463
    · exact bind17_group 29
        fx17_pass_0465 fx17_pass_0466 fx17_pass_0467 fx17_pass_0469
        fx17_pass_0470 fx17_pass_0471 fx17_pass_0473 fx17_pass_0474
        fx17_pass_0475 fx17_pass_0477 fx17_pass_0478 fx17_pass_0479
    · exact bind17_group 30
        fx17_pass_0481 fx17_pass_0482 fx17_pass_0483 fx17_pass_0485
        fx17_pass_0486 fx17_pass_0487 fx17_pass_0489 fx17_pass_0490
        fx17_pass_0491 fx17_pass_0493 fx17_pass_0494 fx17_pass_0495
    · exact bind17_group 31
        fx17_pass_0497 fx17_pass_0498 fx17_pass_0499 fx17_pass_0501
        fx17_pass_0502 fx17_pass_0503 fx17_pass_0505 fx17_pass_0506
        fx17_pass_0507 fx17_pass_0509 fx17_pass_0510 fx17_pass_0511
    · exact bind17_group 32
        fx17_pass_0513 fx17_pass_0514 fx17_pass_0515 fx17_pass_0517
        fx17_pass_0518 fx17_pass_0519 fx17_pass_0521 fx17_pass_0522
        fx17_pass_0523 fx17_pass_0525 fx17_pass_0526 fx17_pass_0527
    · exact bind17_group 33
        fx17_pass_0529 fx17_pass_0530 fx17_pass_0531 fx17_pass_0533
        fx17_pass_0534 fx17_pass_0535 fx17_pass_0537 fx17_pass_0538
        fx17_pass_0539 fx17_pass_0541 fx17_pass_0542 fx17_pass_0543
    · exact bind17_group 34
        fx17_pass_0545 fx17_pass_0546 fx17_pass_0547 fx17_pass_0549
        fx17_pass_0550 fx17_pass_0551 fx17_pass_0553 fx17_pass_0554
        fx17_pass_0555 fx17_pass_0557 fx17_pass_0558 fx17_pass_0559
    · exact bind17_group 35
        fx17_pass_0561 fx17_pass_0562 fx17_pass_0563 fx17_pass_0565
        fx17_pass_0566 fx17_pass_0567 fx17_pass_0569 fx17_pass_0570
        fx17_pass_0571 fx17_pass_0573 fx17_pass_0574 fx17_pass_0575
    · exact bind17_group 36
        fx17_pass_0577 fx17_pass_0578 fx17_pass_0579 fx17_pass_0581
        fx17_pass_0582 fx17_pass_0583 fx17_pass_0585 fx17_pass_0586
        fx17_pass_0587 fx17_pass_0589 fx17_pass_0590 fx17_pass_0591
    · exact bind17_group 37
        fx17_pass_0593 fx17_pass_0594 fx17_pass_0595 fx17_pass_0597
        fx17_pass_0598 fx17_pass_0599 fx17_pass_0601 fx17_pass_0602
        fx17_pass_0603 fx17_pass_0605 fx17_pass_0606 fx17_pass_0607
    · exact bind17_group 38
        fx17_pass_0609 fx17_pass_0610 fx17_pass_0611 fx17_pass_0613
        fx17_pass_0614 fx17_pass_0615 fx17_pass_0617 fx17_pass_0618
        fx17_pass_0619 fx17_pass_0621 fx17_pass_0622 fx17_pass_0623
    · exact bind17_group 39
        fx17_pass_0625 fx17_pass_0626 fx17_pass_0627 fx17_pass_0629
        fx17_pass_0630 fx17_pass_0631 fx17_pass_0633 fx17_pass_0634
        fx17_pass_0635 fx17_pass_0637 fx17_pass_0638 fx17_pass_0639
    · exact bind17_group 40
        fx17_pass_0641 fx17_pass_0642 fx17_pass_0643 fx17_pass_0645
        fx17_pass_0646 fx17_pass_0647 fx17_pass_0649 fx17_pass_0650
        fx17_pass_0651 fx17_pass_0653 fx17_pass_0654 fx17_pass_0655
    · exact bind17_group 41
        fx17_pass_0657 fx17_pass_0658 fx17_pass_0659 fx17_pass_0661
        fx17_pass_0662 fx17_pass_0663 fx17_pass_0665 fx17_pass_0666
        fx17_pass_0667 fx17_pass_0669 fx17_pass_0670 fx17_pass_0671
    · exact bind17_group 42
        fx17_pass_0673 fx17_pass_0674 fx17_pass_0675 fx17_pass_0677
        fx17_pass_0678 fx17_pass_0679 fx17_pass_0681 fx17_pass_0682
        fx17_pass_0683 fx17_pass_0685 fx17_pass_0686 fx17_pass_0687
    · exact bind17_group 43
        fx17_pass_0689 fx17_pass_0690 fx17_pass_0691 fx17_pass_0693
        fx17_pass_0694 fx17_pass_0695 fx17_pass_0697 fx17_pass_0698
        fx17_pass_0699 fx17_pass_0701 fx17_pass_0702 fx17_pass_0703
    · exact bind17_group 44
        fx17_pass_0705 fx17_pass_0706 fx17_pass_0707 fx17_pass_0709
        fx17_pass_0710 fx17_pass_0711 fx17_pass_0713 fx17_pass_0714
        fx17_pass_0715 fx17_pass_0717 fx17_pass_0718 fx17_pass_0719
    · exact bind17_group 45
        fx17_pass_0721 fx17_pass_0722 fx17_pass_0723 fx17_pass_0725
        fx17_pass_0726 fx17_pass_0727 fx17_pass_0729 fx17_pass_0730
        fx17_pass_0731 fx17_pass_0733 fx17_pass_0734 fx17_pass_0735
    · exact bind17_group 46
        fx17_pass_0737 fx17_pass_0738 fx17_pass_0739 fx17_pass_0741
        fx17_pass_0742 fx17_pass_0743 fx17_pass_0745 fx17_pass_0746
        fx17_pass_0747 fx17_pass_0749 fx17_pass_0750 fx17_pass_0751
    · exact bind17_group 47
        fx17_pass_0753 fx17_pass_0754 fx17_pass_0755 fx17_pass_0757
        fx17_pass_0758 fx17_pass_0759 fx17_pass_0761 fx17_pass_0762
        fx17_pass_0763 fx17_pass_0765 fx17_pass_0766 fx17_pass_0767
    · exact bind17_group 48
        fx17_pass_0769 fx17_pass_0770 fx17_pass_0771 fx17_pass_0773
        fx17_pass_0774 fx17_pass_0775 fx17_pass_0777 fx17_pass_0778
        fx17_pass_0779 fx17_pass_0781 fx17_pass_0782 fx17_pass_0783
    · exact bind17_group 49
        fx17_pass_0785 fx17_pass_0786 fx17_pass_0787 fx17_pass_0789
        fx17_pass_0790 fx17_pass_0791 fx17_pass_0793 fx17_pass_0794
        fx17_pass_0795 fx17_pass_0797 fx17_pass_0798 fx17_pass_0799
    · exact bind17_group 50
        fx17_pass_0801 fx17_pass_0802 fx17_pass_0803 fx17_pass_0805
        fx17_pass_0806 fx17_pass_0807 fx17_pass_0809 fx17_pass_0810
        fx17_pass_0811 fx17_pass_0813 fx17_pass_0814 fx17_pass_0815
    · exact bind17_group 51
        fx17_pass_0817 fx17_pass_0818 fx17_pass_0819 fx17_pass_0821
        fx17_pass_0822 fx17_pass_0823 fx17_pass_0825 fx17_pass_0826
        fx17_pass_0827 fx17_pass_0829 fx17_pass_0830 fx17_pass_0831
    · exact bind17_group 52
        fx17_pass_0833 fx17_pass_0834 fx17_pass_0835 fx17_pass_0837
        fx17_pass_0838 fx17_pass_0839 fx17_pass_0841 fx17_pass_0842
        fx17_pass_0843 fx17_pass_0845 fx17_pass_0846 fx17_pass_0847
    · exact bind17_group 53
        fx17_pass_0849 fx17_pass_0850 fx17_pass_0851 fx17_pass_0853
        fx17_pass_0854 fx17_pass_0855 fx17_pass_0857 fx17_pass_0858
        fx17_pass_0859 fx17_pass_0861 fx17_pass_0862 fx17_pass_0863
    · exact bind17_group 54
        fx17_pass_0865 fx17_pass_0866 fx17_pass_0867 fx17_pass_0869
        fx17_pass_0870 fx17_pass_0871 fx17_pass_0873 fx17_pass_0874
        fx17_pass_0875 fx17_pass_0877 fx17_pass_0878 fx17_pass_0879
    · exact bind17_group 55
        fx17_pass_0881 fx17_pass_0882 fx17_pass_0883 fx17_pass_0885
        fx17_pass_0886 fx17_pass_0887 fx17_pass_0889 fx17_pass_0890
        fx17_pass_0891 fx17_pass_0893 fx17_pass_0894 fx17_pass_0895
    · exact bind17_group 56
        fx17_pass_0897 fx17_pass_0898 fx17_pass_0899 fx17_pass_0901
        fx17_pass_0902 fx17_pass_0903 fx17_pass_0905 fx17_pass_0906
        fx17_pass_0907 fx17_pass_0909 fx17_pass_0910 fx17_pass_0911
    · exact bind17_group 57
        fx17_pass_0913 fx17_pass_0914 fx17_pass_0915 fx17_pass_0917
        fx17_pass_0918 fx17_pass_0919 fx17_pass_0921 fx17_pass_0922
        fx17_pass_0923 fx17_pass_0925 fx17_pass_0926 fx17_pass_0927
    · exact bind17_group 58
        fx17_pass_0929 fx17_pass_0930 fx17_pass_0931 fx17_pass_0933
        fx17_pass_0934 fx17_pass_0935 fx17_pass_0937 fx17_pass_0938
        fx17_pass_0939 fx17_pass_0941 fx17_pass_0942 fx17_pass_0943
    · exact bind17_group 59
        fx17_pass_0945 fx17_pass_0946 fx17_pass_0947 fx17_pass_0949
        fx17_pass_0950 fx17_pass_0951 fx17_pass_0953 fx17_pass_0954
        fx17_pass_0955 fx17_pass_0957 fx17_pass_0958 fx17_pass_0959
    · exact bind17_group 60
        fx17_pass_0961 fx17_pass_0962 fx17_pass_0963 fx17_pass_0965
        fx17_pass_0966 fx17_pass_0967 fx17_pass_0969 fx17_pass_0970
        fx17_pass_0971 fx17_pass_0973 fx17_pass_0974 fx17_pass_0975
    · exact bind17_group 61
        fx17_pass_0977 fx17_pass_0978 fx17_pass_0979 fx17_pass_0981
        fx17_pass_0982 fx17_pass_0983 fx17_pass_0985 fx17_pass_0986
        fx17_pass_0987 fx17_pass_0989 fx17_pass_0990 fx17_pass_0991
    · exact bind17_group 62
        fx17_pass_0993 fx17_pass_0994 fx17_pass_0995 fx17_pass_0997
        fx17_pass_0998 fx17_pass_0999 fx17_pass_1001 fx17_pass_1002
        fx17_pass_1003 fx17_pass_1005 fx17_pass_1006 fx17_pass_1007
    · exact bind17_group 63
        fx17_pass_1009 fx17_pass_1010 fx17_pass_1011 fx17_pass_1013
        fx17_pass_1014 fx17_pass_1015 fx17_pass_1017 fx17_pass_1018
        fx17_pass_1019 fx17_pass_1021 fx17_pass_1022 fx17_pass_1023
    · exact bind17_group 64
        fx17_pass_1025 fx17_pass_1026 fx17_pass_1027 fx17_pass_1029
        fx17_pass_1030 fx17_pass_1031 fx17_pass_1033 fx17_pass_1034
        fx17_pass_1035 fx17_pass_1037 fx17_pass_1038 fx17_pass_1039
    · exact bind17_group 65
        fx17_pass_1041 fx17_pass_1042 fx17_pass_1043 fx17_pass_1045
        fx17_pass_1046 fx17_pass_1047 fx17_pass_1049 fx17_pass_1050
        fx17_pass_1051 fx17_pass_1053 fx17_pass_1054 fx17_pass_1055
    · exact bind17_group 66
        fx17_pass_1057 fx17_pass_1058 fx17_pass_1059 fx17_pass_1061
        fx17_pass_1062 fx17_pass_1063 fx17_pass_1065 fx17_pass_1066
        fx17_pass_1067 fx17_pass_1069 fx17_pass_1070 fx17_pass_1071
    · exact bind17_group 67
        fx17_pass_1073 fx17_pass_1074 fx17_pass_1075 fx17_pass_1077
        fx17_pass_1078 fx17_pass_1079 fx17_pass_1081 fx17_pass_1082
        fx17_pass_1083 fx17_pass_1085 fx17_pass_1086 fx17_pass_1087
    · exact bind17_group 68
        fx17_pass_1089 fx17_pass_1090 fx17_pass_1091 fx17_pass_1093
        fx17_pass_1094 fx17_pass_1095 fx17_pass_1097 fx17_pass_1098
        fx17_pass_1099 fx17_pass_1101 fx17_pass_1102 fx17_pass_1103
    · exact bind17_group 69
        fx17_pass_1105 fx17_pass_1106 fx17_pass_1107 fx17_pass_1109
        fx17_pass_1110 fx17_pass_1111 fx17_pass_1113 fx17_pass_1114
        fx17_pass_1115 fx17_pass_1117 fx17_pass_1118 fx17_pass_1119
    · exact bind17_group 70
        fx17_pass_1121 fx17_pass_1122 fx17_pass_1123 fx17_pass_1125
        fx17_pass_1126 fx17_pass_1127 fx17_pass_1129 fx17_pass_1130
        fx17_pass_1131 fx17_pass_1133 fx17_pass_1134 fx17_pass_1135
    · exact bind17_group 71
        fx17_pass_1137 fx17_pass_1138 fx17_pass_1139 fx17_pass_1141
        fx17_pass_1142 fx17_pass_1143 fx17_pass_1145 fx17_pass_1146
        fx17_pass_1147 fx17_pass_1149 fx17_pass_1150 fx17_pass_1151
    · exact bind17_group 72
        fx17_pass_1153 fx17_pass_1154 fx17_pass_1155 fx17_pass_1157
        fx17_pass_1158 fx17_pass_1159 fx17_pass_1161 fx17_pass_1162
        fx17_pass_1163 fx17_pass_1165 fx17_pass_1166 fx17_pass_1167
    · exact bind17_group 73
        fx17_pass_1169 fx17_pass_1170 fx17_pass_1171 fx17_pass_1173
        fx17_pass_1174 fx17_pass_1175 fx17_pass_1177 fx17_pass_1178
        fx17_pass_1179 fx17_pass_1181 fx17_pass_1182 fx17_pass_1183
    · exact bind17_group 74
        fx17_pass_1185 fx17_pass_1186 fx17_pass_1187 fx17_pass_1189
        fx17_pass_1190 fx17_pass_1191 fx17_pass_1193 fx17_pass_1194
        fx17_pass_1195 fx17_pass_1197 fx17_pass_1198 fx17_pass_1199
    · exact bind17_group 75
        fx17_pass_1201 fx17_pass_1202 fx17_pass_1203 fx17_pass_1205
        fx17_pass_1206 fx17_pass_1207 fx17_pass_1209 fx17_pass_1210
        fx17_pass_1211 fx17_pass_1213 fx17_pass_1214 fx17_pass_1215
    · exact bind17_group 76
        fx17_pass_1217 fx17_pass_1218 fx17_pass_1219 fx17_pass_1221
        fx17_pass_1222 fx17_pass_1223 fx17_pass_1225 fx17_pass_1226
        fx17_pass_1227 fx17_pass_1229 fx17_pass_1230 fx17_pass_1231
    · exact bind17_group 77
        fx17_pass_1233 fx17_pass_1234 fx17_pass_1235 fx17_pass_1237
        fx17_pass_1238 fx17_pass_1239 fx17_pass_1241 fx17_pass_1242
        fx17_pass_1243 fx17_pass_1245 fx17_pass_1246 fx17_pass_1247
    · exact bind17_group 78
        fx17_pass_1249 fx17_pass_1250 fx17_pass_1251 fx17_pass_1253
        fx17_pass_1254 fx17_pass_1255 fx17_pass_1257 fx17_pass_1258
        fx17_pass_1259 fx17_pass_1261 fx17_pass_1262 fx17_pass_1263
    · exact bind17_group 79
        fx17_pass_1265 fx17_pass_1266 fx17_pass_1267 fx17_pass_1269
        fx17_pass_1270 fx17_pass_1271 fx17_pass_1273 fx17_pass_1274
        fx17_pass_1275 fx17_pass_1277 fx17_pass_1278 fx17_pass_1279
    · exact bind17_group 80
        fx17_pass_1281 fx17_pass_1282 fx17_pass_1283 fx17_pass_1285
        fx17_pass_1286 fx17_pass_1287 fx17_pass_1289 fx17_pass_1290
        fx17_pass_1291 fx17_pass_1293 fx17_pass_1294 fx17_pass_1295
    · exact bind17_group 81
        fx17_pass_1297 fx17_pass_1298 fx17_pass_1299 fx17_pass_1301
        fx17_pass_1302 fx17_pass_1303 fx17_pass_1305 fx17_pass_1306
        fx17_pass_1307 fx17_pass_1309 fx17_pass_1310 fx17_pass_1311
    · exact bind17_group 82
        fx17_pass_1313 fx17_pass_1314 fx17_pass_1315 fx17_pass_1317
        fx17_pass_1318 fx17_pass_1319 fx17_pass_1321 fx17_pass_1322
        fx17_pass_1323 fx17_pass_1325 fx17_pass_1326 fx17_pass_1327
    · exact bind17_group 83
        fx17_pass_1329 fx17_pass_1330 fx17_pass_1331 fx17_pass_1333
        fx17_pass_1334 fx17_pass_1335 fx17_pass_1337 fx17_pass_1338
        fx17_pass_1339 fx17_pass_1341 fx17_pass_1342 fx17_pass_1343
    · exact bind17_group 84
        fx17_pass_1345 fx17_pass_1346 fx17_pass_1347 fx17_pass_1349
        fx17_pass_1350 fx17_pass_1351 fx17_pass_1353 fx17_pass_1354
        fx17_pass_1355 fx17_pass_1357 fx17_pass_1358 fx17_pass_1359
    · exact bind17_group 85
        fx17_pass_1361 fx17_pass_1362 fx17_pass_1363 fx17_pass_1365
        fx17_pass_1366 fx17_pass_1367 fx17_pass_1369 fx17_pass_1370
        fx17_pass_1371 fx17_pass_1373 fx17_pass_1374 fx17_pass_1375
    · exact bind17_group 86
        fx17_pass_1377 fx17_pass_1378 fx17_pass_1379 fx17_pass_1381
        fx17_pass_1382 fx17_pass_1383 fx17_pass_1385 fx17_pass_1386
        fx17_pass_1387 fx17_pass_1389 fx17_pass_1390 fx17_pass_1391
    · exact bind17_group 87
        fx17_pass_1393 fx17_pass_1394 fx17_pass_1395 fx17_pass_1397
        fx17_pass_1398 fx17_pass_1399 fx17_pass_1401 fx17_pass_1402
        fx17_pass_1403 fx17_pass_1405 fx17_pass_1406 fx17_pass_1407
    · exact bind17_group 88
        fx17_pass_1409 fx17_pass_1410 fx17_pass_1411 fx17_pass_1413
        fx17_pass_1414 fx17_pass_1415 fx17_pass_1417 fx17_pass_1418
        fx17_pass_1419 fx17_pass_1421 fx17_pass_1422 fx17_pass_1423
    · exact bind17_group 89
        fx17_pass_1425 fx17_pass_1426 fx17_pass_1427 fx17_pass_1429
        fx17_pass_1430 fx17_pass_1431 fx17_pass_1433 fx17_pass_1434
        fx17_pass_1435 fx17_pass_1437 fx17_pass_1438 fx17_pass_1439
    · exact bind17_group 90
        fx17_pass_1441 fx17_pass_1442 fx17_pass_1443 fx17_pass_1445
        fx17_pass_1446 fx17_pass_1447 fx17_pass_1449 fx17_pass_1450
        fx17_pass_1451 fx17_pass_1453 fx17_pass_1454 fx17_pass_1455
    · exact bind17_group 91
        fx17_pass_1457 fx17_pass_1458 fx17_pass_1459 fx17_pass_1461
        fx17_pass_1462 fx17_pass_1463 fx17_pass_1465 fx17_pass_1466
        fx17_pass_1467 fx17_pass_1469 fx17_pass_1470 fx17_pass_1471
    · exact bind17_group 92
        fx17_pass_1473 fx17_pass_1474 fx17_pass_1475 fx17_pass_1477
        fx17_pass_1478 fx17_pass_1479 fx17_pass_1481 fx17_pass_1482
        fx17_pass_1483 fx17_pass_1485 fx17_pass_1486 fx17_pass_1487
    · exact bind17_group 93
        fx17_pass_1489 fx17_pass_1490 fx17_pass_1491 fx17_pass_1493
        fx17_pass_1494 fx17_pass_1495 fx17_pass_1497 fx17_pass_1498
        fx17_pass_1499 fx17_pass_1501 fx17_pass_1502 fx17_pass_1503
    · exact bind17_group 94
        fx17_pass_1505 fx17_pass_1506 fx17_pass_1507 fx17_pass_1509
        fx17_pass_1510 fx17_pass_1511 fx17_pass_1513 fx17_pass_1514
        fx17_pass_1515 fx17_pass_1517 fx17_pass_1518 fx17_pass_1519
    · exact bind17_group 95
        fx17_pass_1521 fx17_pass_1522 fx17_pass_1523 fx17_pass_1525
        fx17_pass_1526 fx17_pass_1527 fx17_pass_1529 fx17_pass_1530
        fx17_pass_1531 fx17_pass_1533 fx17_pass_1534 fx17_pass_1535
    · exact bind17_group 96
        fx17_pass_1537 fx17_pass_1538 fx17_pass_1539 fx17_pass_1541
        fx17_pass_1542 fx17_pass_1543 fx17_pass_1545 fx17_pass_1546
        fx17_pass_1547 fx17_pass_1549 fx17_pass_1550 fx17_pass_1551
    · exact bind17_group 97
        fx17_pass_1553 fx17_pass_1554 fx17_pass_1555 fx17_pass_1557
        fx17_pass_1558 fx17_pass_1559 fx17_pass_1561 fx17_pass_1562
        fx17_pass_1563 fx17_pass_1565 fx17_pass_1566 fx17_pass_1567
    · exact bind17_group 98
        fx17_pass_1569 fx17_pass_1570 fx17_pass_1571 fx17_pass_1573
        fx17_pass_1574 fx17_pass_1575 fx17_pass_1577 fx17_pass_1578
        fx17_pass_1579 fx17_pass_1581 fx17_pass_1582 fx17_pass_1583
    · exact bind17_group 99
        fx17_pass_1585 fx17_pass_1586 fx17_pass_1587 fx17_pass_1589
        fx17_pass_1590 fx17_pass_1591 fx17_pass_1593 fx17_pass_1594
        fx17_pass_1595 fx17_pass_1597 fx17_pass_1598 fx17_pass_1599
    · exact bind17_group 100
        fx17_pass_1601 fx17_pass_1602 fx17_pass_1603 fx17_pass_1605
        fx17_pass_1606 fx17_pass_1607 fx17_pass_1609 fx17_pass_1610
        fx17_pass_1611 fx17_pass_1613 fx17_pass_1614 fx17_pass_1615
    · exact bind17_group 101
        fx17_pass_1617 fx17_pass_1618 fx17_pass_1619 fx17_pass_1621
        fx17_pass_1622 fx17_pass_1623 fx17_pass_1625 fx17_pass_1626
        fx17_pass_1627 fx17_pass_1629 fx17_pass_1630 fx17_pass_1631
    · exact bind17_group 102
        fx17_pass_1633 fx17_pass_1634 fx17_pass_1635 fx17_pass_1637
        fx17_pass_1638 fx17_pass_1639 fx17_pass_1641 fx17_pass_1642
        fx17_pass_1643 fx17_pass_1645 fx17_pass_1646 fx17_pass_1647
    · exact bind17_group 103
        fx17_pass_1649 fx17_pass_1650 fx17_pass_1651 fx17_pass_1653
        fx17_pass_1654 fx17_pass_1655 fx17_pass_1657 fx17_pass_1658
        fx17_pass_1659 fx17_pass_1661 fx17_pass_1662 fx17_pass_1663
    · exact bind17_group 104
        fx17_pass_1665 fx17_pass_1666 fx17_pass_1667 fx17_pass_1669
        fx17_pass_1670 fx17_pass_1671 fx17_pass_1673 fx17_pass_1674
        fx17_pass_1675 fx17_pass_1677 fx17_pass_1678 fx17_pass_1679
    · exact bind17_group 105
        fx17_pass_1681 fx17_pass_1682 fx17_pass_1683 fx17_pass_1685
        fx17_pass_1686 fx17_pass_1687 fx17_pass_1689 fx17_pass_1690
        fx17_pass_1691 fx17_pass_1693 fx17_pass_1694 fx17_pass_1695
    · exact bind17_group 106
        fx17_pass_1697 fx17_pass_1698 fx17_pass_1699 fx17_pass_1701
        fx17_pass_1702 fx17_pass_1703 fx17_pass_1705 fx17_pass_1706
        fx17_pass_1707 fx17_pass_1709 fx17_pass_1710 fx17_pass_1711
    · exact bind17_group 107
        fx17_pass_1713 fx17_pass_1714 fx17_pass_1715 fx17_pass_1717
        fx17_pass_1718 fx17_pass_1719 fx17_pass_1721 fx17_pass_1722
        fx17_pass_1723 fx17_pass_1725 fx17_pass_1726 fx17_pass_1727
    · exact bind17_group 108
        fx17_pass_1729 fx17_pass_1730 fx17_pass_1731 fx17_pass_1733
        fx17_pass_1734 fx17_pass_1735 fx17_pass_1737 fx17_pass_1738
        fx17_pass_1739 fx17_pass_1741 fx17_pass_1742 fx17_pass_1743
    · exact bind17_group 109
        fx17_pass_1745 fx17_pass_1746 fx17_pass_1747 fx17_pass_1749
        fx17_pass_1750 fx17_pass_1751 fx17_pass_1753 fx17_pass_1754
        fx17_pass_1755 fx17_pass_1757 fx17_pass_1758 fx17_pass_1759
    · exact bind17_group 110
        fx17_pass_1761 fx17_pass_1762 fx17_pass_1763 fx17_pass_1765
        fx17_pass_1766 fx17_pass_1767 fx17_pass_1769 fx17_pass_1770
        fx17_pass_1771 fx17_pass_1773 fx17_pass_1774 fx17_pass_1775
    · exact bind17_group 111
        fx17_pass_1777 fx17_pass_1778 fx17_pass_1779 fx17_pass_1781
        fx17_pass_1782 fx17_pass_1783 fx17_pass_1785 fx17_pass_1786
        fx17_pass_1787 fx17_pass_1789 fx17_pass_1790 fx17_pass_1791
    · exact bind17_group 112
        fx17_pass_1793 fx17_pass_1794 fx17_pass_1795 fx17_pass_1797
        fx17_pass_1798 fx17_pass_1799 fx17_pass_1801 fx17_pass_1802
        fx17_pass_1803 fx17_pass_1805 fx17_pass_1806 fx17_pass_1807
    · exact bind17_group 113
        fx17_pass_1809 fx17_pass_1810 fx17_pass_1811 fx17_pass_1813
        fx17_pass_1814 fx17_pass_1815 fx17_pass_1817 fx17_pass_1818
        fx17_pass_1819 fx17_pass_1821 fx17_pass_1822 fx17_pass_1823
    · exact bind17_group 114
        fx17_pass_1825 fx17_pass_1826 fx17_pass_1827 fx17_pass_1829
        fx17_pass_1830 fx17_pass_1831 fx17_pass_1833 fx17_pass_1834
        fx17_pass_1835 fx17_pass_1837 fx17_pass_1838 fx17_pass_1839
    · exact bind17_group 115
        fx17_pass_1841 fx17_pass_1842 fx17_pass_1843 fx17_pass_1845
        fx17_pass_1846 fx17_pass_1847 fx17_pass_1849 fx17_pass_1850
        fx17_pass_1851 fx17_pass_1853 fx17_pass_1854 fx17_pass_1855
    · exact bind17_group 116
        fx17_pass_1857 fx17_pass_1858 fx17_pass_1859 fx17_pass_1861
        fx17_pass_1862 fx17_pass_1863 fx17_pass_1865 fx17_pass_1866
        fx17_pass_1867 fx17_pass_1869 fx17_pass_1870 fx17_pass_1871
    · exact bind17_group 117
        fx17_pass_1873 fx17_pass_1874 fx17_pass_1875 fx17_pass_1877
        fx17_pass_1878 fx17_pass_1879 fx17_pass_1881 fx17_pass_1882
        fx17_pass_1883 fx17_pass_1885 fx17_pass_1886 fx17_pass_1887
    · exact bind17_group 118
        fx17_pass_1889 fx17_pass_1890 fx17_pass_1891 fx17_pass_1893
        fx17_pass_1894 fx17_pass_1895 fx17_pass_1897 fx17_pass_1898
        fx17_pass_1899 fx17_pass_1901 fx17_pass_1902 fx17_pass_1903
    · exact bind17_group 119
        fx17_pass_1905 fx17_pass_1906 fx17_pass_1907 fx17_pass_1909
        fx17_pass_1910 fx17_pass_1911 fx17_pass_1913 fx17_pass_1914
        fx17_pass_1915 fx17_pass_1917 fx17_pass_1918 fx17_pass_1919
    · exact bind17_group 120
        fx17_pass_1921 fx17_pass_1922 fx17_pass_1923 fx17_pass_1925
        fx17_pass_1926 fx17_pass_1927 fx17_pass_1929 fx17_pass_1930
        fx17_pass_1931 fx17_pass_1933 fx17_pass_1934 fx17_pass_1935
    · exact bind17_group 121
        fx17_pass_1937 fx17_pass_1938 fx17_pass_1939 fx17_pass_1941
        fx17_pass_1942 fx17_pass_1943 fx17_pass_1945 fx17_pass_1946
        fx17_pass_1947 fx17_pass_1949 fx17_pass_1950 fx17_pass_1951
    · exact bind17_group 122
        fx17_pass_1953 fx17_pass_1954 fx17_pass_1955 fx17_pass_1957
        fx17_pass_1958 fx17_pass_1959 fx17_pass_1961 fx17_pass_1962
        fx17_pass_1963 fx17_pass_1965 fx17_pass_1966 fx17_pass_1967
    · exact bind17_group 123
        fx17_pass_1969 fx17_pass_1970 fx17_pass_1971 fx17_pass_1973
        fx17_pass_1974 fx17_pass_1975 fx17_pass_1977 fx17_pass_1978
        fx17_pass_1979 fx17_pass_1981 fx17_pass_1982 fx17_pass_1983
    · exact bind17_group 124
        fx17_pass_1985 fx17_pass_1986 fx17_pass_1987 fx17_pass_1989
        fx17_pass_1990 fx17_pass_1991 fx17_pass_1993 fx17_pass_1994
        fx17_pass_1995 fx17_pass_1997 fx17_pass_1998 fx17_pass_1999
    · exact bind17_group 125
        fx17_pass_2001 fx17_pass_2002 fx17_pass_2003 fx17_pass_2005
        fx17_pass_2006 fx17_pass_2007 fx17_pass_2009 fx17_pass_2010
        fx17_pass_2011 fx17_pass_2013 fx17_pass_2014 fx17_pass_2015
    · exact bind17_group 126
        fx17_pass_2017 fx17_pass_2018 fx17_pass_2019 fx17_pass_2021
        fx17_pass_2022 fx17_pass_2023 fx17_pass_2025 fx17_pass_2026
        fx17_pass_2027 fx17_pass_2029 fx17_pass_2030 fx17_pass_2031
    · exact bind17_group 127
        fx17_pass_2033 fx17_pass_2034 fx17_pass_2035 fx17_pass_2037
        fx17_pass_2038 fx17_pass_2039 fx17_pass_2041 fx17_pass_2042
        fx17_pass_2043 fx17_pass_2045 fx17_pass_2046 fx17_pass_2047
    · exact bind17_group 128
        fx17_pass_2049 fx17_pass_2050 fx17_pass_2051 fx17_pass_2053
        fx17_pass_2054 fx17_pass_2055 fx17_pass_2057 fx17_pass_2058
        fx17_pass_2059 fx17_pass_2061 fx17_pass_2062 fx17_pass_2063
    · exact bind17_group 129
        fx17_pass_2065 fx17_pass_2066 fx17_pass_2067 fx17_pass_2069
        fx17_pass_2070 fx17_pass_2071 fx17_pass_2073 fx17_pass_2074
        fx17_pass_2075 fx17_pass_2077 fx17_pass_2078 fx17_pass_2079
    · exact bind17_group 130
        fx17_pass_2081 fx17_pass_2082 fx17_pass_2083 fx17_pass_2085
        fx17_pass_2086 fx17_pass_2087 fx17_pass_2089 fx17_pass_2090
        fx17_pass_2091 fx17_pass_2093 fx17_pass_2094 fx17_pass_2095
    · exact bind17_group 131
        fx17_pass_2097 fx17_pass_2098 fx17_pass_2099 fx17_pass_2101
        fx17_pass_2102 fx17_pass_2103 fx17_pass_2105 fx17_pass_2106
        fx17_pass_2107 fx17_pass_2109 fx17_pass_2110 fx17_pass_2111
    · exact bind17_group 132
        fx17_pass_2113 fx17_pass_2114 fx17_pass_2115 fx17_pass_2117
        fx17_pass_2118 fx17_pass_2119 fx17_pass_2121 fx17_pass_2122
        fx17_pass_2123 fx17_pass_2125 fx17_pass_2126 fx17_pass_2127
    · exact bind17_group 133
        fx17_pass_2129 fx17_pass_2130 fx17_pass_2131 fx17_pass_2133
        fx17_pass_2134 fx17_pass_2135 fx17_pass_2137 fx17_pass_2138
        fx17_pass_2139 fx17_pass_2141 fx17_pass_2142 fx17_pass_2143
    · exact bind17_group 134
        fx17_pass_2145 fx17_pass_2146 fx17_pass_2147 fx17_pass_2149
        fx17_pass_2150 fx17_pass_2151 fx17_pass_2153 fx17_pass_2154
        fx17_pass_2155 fx17_pass_2157 fx17_pass_2158 fx17_pass_2159
    · exact bind17_group 135
        fx17_pass_2161 fx17_pass_2162 fx17_pass_2163 fx17_pass_2165
        fx17_pass_2166 fx17_pass_2167 fx17_pass_2169 fx17_pass_2170
        fx17_pass_2171 fx17_pass_2173 fx17_pass_2174 fx17_pass_2175
    · exact bind17_group 136
        fx17_pass_2177 fx17_pass_2178 fx17_pass_2179 fx17_pass_2181
        fx17_pass_2182 fx17_pass_2183 fx17_pass_2185 fx17_pass_2186
        fx17_pass_2187 fx17_pass_2189 fx17_pass_2190 fx17_pass_2191
    · exact bind17_group 137
        fx17_pass_2193 fx17_pass_2194 fx17_pass_2195 fx17_pass_2197
        fx17_pass_2198 fx17_pass_2199 fx17_pass_2201 fx17_pass_2202
        fx17_pass_2203 fx17_pass_2205 fx17_pass_2206 fx17_pass_2207
    · exact bind17_group 138
        fx17_pass_2209 fx17_pass_2210 fx17_pass_2211 fx17_pass_2213
        fx17_pass_2214 fx17_pass_2215 fx17_pass_2217 fx17_pass_2218
        fx17_pass_2219 fx17_pass_2221 fx17_pass_2222 fx17_pass_2223
    · exact bind17_group 139
        fx17_pass_2225 fx17_pass_2226 fx17_pass_2227 fx17_pass_2229
        fx17_pass_2230 fx17_pass_2231 fx17_pass_2233 fx17_pass_2234
        fx17_pass_2235 fx17_pass_2237 fx17_pass_2238 fx17_pass_2239
    · exact bind17_group 140
        fx17_pass_2241 fx17_pass_2242 fx17_pass_2243 fx17_pass_2245
        fx17_pass_2246 fx17_pass_2247 fx17_pass_2249 fx17_pass_2250
        fx17_pass_2251 fx17_pass_2253 fx17_pass_2254 fx17_pass_2255
    · exact bind17_group 141
        fx17_pass_2257 fx17_pass_2258 fx17_pass_2259 fx17_pass_2261
        fx17_pass_2262 fx17_pass_2263 fx17_pass_2265 fx17_pass_2266
        fx17_pass_2267 fx17_pass_2269 fx17_pass_2270 fx17_pass_2271
    · exact bind17_group 142
        fx17_pass_2273 fx17_pass_2274 fx17_pass_2275 fx17_pass_2277
        fx17_pass_2278 fx17_pass_2279 fx17_pass_2281 fx17_pass_2282
        fx17_pass_2283 fx17_pass_2285 fx17_pass_2286 fx17_pass_2287
    · exact bind17_group 143
        fx17_pass_2289 fx17_pass_2290 fx17_pass_2291 fx17_pass_2293
        fx17_pass_2294 fx17_pass_2295 fx17_pass_2297 fx17_pass_2298
        fx17_pass_2299 fx17_pass_2301 fx17_pass_2302 fx17_pass_2303
    · exact bind17_group 144
        fx17_pass_2305 fx17_pass_2306 fx17_pass_2307 fx17_pass_2309
        fx17_pass_2310 fx17_pass_2311 fx17_pass_2313 fx17_pass_2314
        fx17_pass_2315 fx17_pass_2317 fx17_pass_2318 fx17_pass_2319
    · exact bind17_group 145
        fx17_pass_2321 fx17_pass_2322 fx17_pass_2323 fx17_pass_2325
        fx17_pass_2326 fx17_pass_2327 fx17_pass_2329 fx17_pass_2330
        fx17_pass_2331 fx17_pass_2333 fx17_pass_2334 fx17_pass_2335
    · exact bind17_group 146
        fx17_pass_2337 fx17_pass_2338 fx17_pass_2339 fx17_pass_2341
        fx17_pass_2342 fx17_pass_2343 fx17_pass_2345 fx17_pass_2346
        fx17_pass_2347 fx17_pass_2349 fx17_pass_2350 fx17_pass_2351
    · exact bind17_group 147
        fx17_pass_2353 fx17_pass_2354 fx17_pass_2355 fx17_pass_2357
        fx17_pass_2358 fx17_pass_2359 fx17_pass_2361 fx17_pass_2362
        fx17_pass_2363 fx17_pass_2365 fx17_pass_2366 fx17_pass_2367
    · exact bind17_group 148
        fx17_pass_2369 fx17_pass_2370 fx17_pass_2371 fx17_pass_2373
        fx17_pass_2374 fx17_pass_2375 fx17_pass_2377 fx17_pass_2378
        fx17_pass_2379 fx17_pass_2381 fx17_pass_2382 fx17_pass_2383
    · exact bind17_group 149
        fx17_pass_2385 fx17_pass_2386 fx17_pass_2387 fx17_pass_2389
        fx17_pass_2390 fx17_pass_2391 fx17_pass_2393 fx17_pass_2394
        fx17_pass_2395 fx17_pass_2397 fx17_pass_2398 fx17_pass_2399
    · exact bind17_group 150
        fx17_pass_2401 fx17_pass_2402 fx17_pass_2403 fx17_pass_2405
        fx17_pass_2406 fx17_pass_2407 fx17_pass_2409 fx17_pass_2410
        fx17_pass_2411 fx17_pass_2413 fx17_pass_2414 fx17_pass_2415
    · exact bind17_group 151
        fx17_pass_2417 fx17_pass_2418 fx17_pass_2419 fx17_pass_2421
        fx17_pass_2422 fx17_pass_2423 fx17_pass_2425 fx17_pass_2426
        fx17_pass_2427 fx17_pass_2429 fx17_pass_2430 fx17_pass_2431
    · exact bind17_group 152
        fx17_pass_2433 fx17_pass_2434 fx17_pass_2435 fx17_pass_2437
        fx17_pass_2438 fx17_pass_2439 fx17_pass_2441 fx17_pass_2442
        fx17_pass_2443 fx17_pass_2445 fx17_pass_2446 fx17_pass_2447
    · exact bind17_group 153
        fx17_pass_2449 fx17_pass_2450 fx17_pass_2451 fx17_pass_2453
        fx17_pass_2454 fx17_pass_2455 fx17_pass_2457 fx17_pass_2458
        fx17_pass_2459 fx17_pass_2461 fx17_pass_2462 fx17_pass_2463
    · exact bind17_group 154
        fx17_pass_2465 fx17_pass_2466 fx17_pass_2467 fx17_pass_2469
        fx17_pass_2470 fx17_pass_2471 fx17_pass_2473 fx17_pass_2474
        fx17_pass_2475 fx17_pass_2477 fx17_pass_2478 fx17_pass_2479
    · exact bind17_group 155
        fx17_pass_2481 fx17_pass_2482 fx17_pass_2483 fx17_pass_2485
        fx17_pass_2486 fx17_pass_2487 fx17_pass_2489 fx17_pass_2490
        fx17_pass_2491 fx17_pass_2493 fx17_pass_2494 fx17_pass_2495
    · exact bind17_group 156
        fx17_pass_2497 fx17_pass_2498 fx17_pass_2499 fx17_pass_2501
        fx17_pass_2502 fx17_pass_2503 fx17_pass_2505 fx17_pass_2506
        fx17_pass_2507 fx17_pass_2509 fx17_pass_2510 fx17_pass_2511
    · exact bind17_group 157
        fx17_pass_2513 fx17_pass_2514 fx17_pass_2515 fx17_pass_2517
        fx17_pass_2518 fx17_pass_2519 fx17_pass_2521 fx17_pass_2522
        fx17_pass_2523 fx17_pass_2525 fx17_pass_2526 fx17_pass_2527
    · exact bind17_group 158
        fx17_pass_2529 fx17_pass_2530 fx17_pass_2531 fx17_pass_2533
        fx17_pass_2534 fx17_pass_2535 fx17_pass_2537 fx17_pass_2538
        fx17_pass_2539 fx17_pass_2541 fx17_pass_2542 fx17_pass_2543
    · exact bind17_group 159
        fx17_pass_2545 fx17_pass_2546 fx17_pass_2547 fx17_pass_2549
        fx17_pass_2550 fx17_pass_2551 fx17_pass_2553 fx17_pass_2554
        fx17_pass_2555 fx17_pass_2557 fx17_pass_2558 fx17_pass_2559
    · exact bind17_group 160
        fx17_pass_2561 fx17_pass_2562 fx17_pass_2563 fx17_pass_2565
        fx17_pass_2566 fx17_pass_2567 fx17_pass_2569 fx17_pass_2570
        fx17_pass_2571 fx17_pass_2573 fx17_pass_2574 fx17_pass_2575
    · exact bind17_group 161
        fx17_pass_2577 fx17_pass_2578 fx17_pass_2579 fx17_pass_2581
        fx17_pass_2582 fx17_pass_2583 fx17_pass_2585 fx17_pass_2586
        fx17_pass_2587 fx17_pass_2589 fx17_pass_2590 fx17_pass_2591
  intro j hj hm
  have hh := h (j/16) (by omega) (j%16) (by omega)
  rw [Nat.div_add_mod] at hh
  exact hh hm

end Selection
