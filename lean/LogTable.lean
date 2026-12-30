import TablePart0
import TablePart1
import TablePart2
import TablePart3
import TablePart4
import TablePart5
import TablePart6
import TablePart7
namespace L3.Table
set_option maxHeartbeats 20000000
theorem exhaustive (i : Nat) (hi : i ≤ T) : check i = true := by
  unfold T at hi
  by_cases h64 : i < 131072
  ·
    by_cases h32 : i < 65536
    ·
      by_cases h16 : i < 32768
      ·
        by_cases h8 : i < 16384
        ·
          by_cases h4 : i < 8192
          ·
            by_cases h2 : i < 4096
            ·
              by_cases h1 : i < 2048
              ·
                exact batch_sound _ _ _ block0 (by omega) (by omega)
              exact batch_sound _ _ _ block1 (by omega) (by omega)
            by_cases h3 : i < 6144
            ·
              exact batch_sound _ _ _ block2 (by omega) (by omega)
            exact batch_sound _ _ _ block3 (by omega) (by omega)
          by_cases h6 : i < 12288
          ·
            by_cases h5 : i < 10240
            ·
              exact batch_sound _ _ _ block4 (by omega) (by omega)
            exact batch_sound _ _ _ block5 (by omega) (by omega)
          by_cases h7 : i < 14336
          ·
            exact batch_sound _ _ _ block6 (by omega) (by omega)
          exact batch_sound _ _ _ block7 (by omega) (by omega)
        by_cases h12 : i < 24576
        ·
          by_cases h10 : i < 20480
          ·
            by_cases h9 : i < 18432
            ·
              exact batch_sound _ _ _ block8 (by omega) (by omega)
            exact batch_sound _ _ _ block9 (by omega) (by omega)
          by_cases h11 : i < 22528
          ·
            exact batch_sound _ _ _ block10 (by omega) (by omega)
          exact batch_sound _ _ _ block11 (by omega) (by omega)
        by_cases h14 : i < 28672
        ·
          by_cases h13 : i < 26624
          ·
            exact batch_sound _ _ _ block12 (by omega) (by omega)
          exact batch_sound _ _ _ block13 (by omega) (by omega)
        by_cases h15 : i < 30720
        ·
          exact batch_sound _ _ _ block14 (by omega) (by omega)
        exact batch_sound _ _ _ block15 (by omega) (by omega)
      by_cases h24 : i < 49152
      ·
        by_cases h20 : i < 40960
        ·
          by_cases h18 : i < 36864
          ·
            by_cases h17 : i < 34816
            ·
              exact batch_sound _ _ _ block16 (by omega) (by omega)
            exact batch_sound _ _ _ block17 (by omega) (by omega)
          by_cases h19 : i < 38912
          ·
            exact batch_sound _ _ _ block18 (by omega) (by omega)
          exact batch_sound _ _ _ block19 (by omega) (by omega)
        by_cases h22 : i < 45056
        ·
          by_cases h21 : i < 43008
          ·
            exact batch_sound _ _ _ block20 (by omega) (by omega)
          exact batch_sound _ _ _ block21 (by omega) (by omega)
        by_cases h23 : i < 47104
        ·
          exact batch_sound _ _ _ block22 (by omega) (by omega)
        exact batch_sound _ _ _ block23 (by omega) (by omega)
      by_cases h28 : i < 57344
      ·
        by_cases h26 : i < 53248
        ·
          by_cases h25 : i < 51200
          ·
            exact batch_sound _ _ _ block24 (by omega) (by omega)
          exact batch_sound _ _ _ block25 (by omega) (by omega)
        by_cases h27 : i < 55296
        ·
          exact batch_sound _ _ _ block26 (by omega) (by omega)
        exact batch_sound _ _ _ block27 (by omega) (by omega)
      by_cases h30 : i < 61440
      ·
        by_cases h29 : i < 59392
        ·
          exact batch_sound _ _ _ block28 (by omega) (by omega)
        exact batch_sound _ _ _ block29 (by omega) (by omega)
      by_cases h31 : i < 63488
      ·
        exact batch_sound _ _ _ block30 (by omega) (by omega)
      exact batch_sound _ _ _ block31 (by omega) (by omega)
    by_cases h48 : i < 98304
    ·
      by_cases h40 : i < 81920
      ·
        by_cases h36 : i < 73728
        ·
          by_cases h34 : i < 69632
          ·
            by_cases h33 : i < 67584
            ·
              exact batch_sound _ _ _ block32 (by omega) (by omega)
            exact batch_sound _ _ _ block33 (by omega) (by omega)
          by_cases h35 : i < 71680
          ·
            exact batch_sound _ _ _ block34 (by omega) (by omega)
          exact batch_sound _ _ _ block35 (by omega) (by omega)
        by_cases h38 : i < 77824
        ·
          by_cases h37 : i < 75776
          ·
            exact batch_sound _ _ _ block36 (by omega) (by omega)
          exact batch_sound _ _ _ block37 (by omega) (by omega)
        by_cases h39 : i < 79872
        ·
          exact batch_sound _ _ _ block38 (by omega) (by omega)
        exact batch_sound _ _ _ block39 (by omega) (by omega)
      by_cases h44 : i < 90112
      ·
        by_cases h42 : i < 86016
        ·
          by_cases h41 : i < 83968
          ·
            exact batch_sound _ _ _ block40 (by omega) (by omega)
          exact batch_sound _ _ _ block41 (by omega) (by omega)
        by_cases h43 : i < 88064
        ·
          exact batch_sound _ _ _ block42 (by omega) (by omega)
        exact batch_sound _ _ _ block43 (by omega) (by omega)
      by_cases h46 : i < 94208
      ·
        by_cases h45 : i < 92160
        ·
          exact batch_sound _ _ _ block44 (by omega) (by omega)
        exact batch_sound _ _ _ block45 (by omega) (by omega)
      by_cases h47 : i < 96256
      ·
        exact batch_sound _ _ _ block46 (by omega) (by omega)
      exact batch_sound _ _ _ block47 (by omega) (by omega)
    by_cases h56 : i < 114688
    ·
      by_cases h52 : i < 106496
      ·
        by_cases h50 : i < 102400
        ·
          by_cases h49 : i < 100352
          ·
            exact batch_sound _ _ _ block48 (by omega) (by omega)
          exact batch_sound _ _ _ block49 (by omega) (by omega)
        by_cases h51 : i < 104448
        ·
          exact batch_sound _ _ _ block50 (by omega) (by omega)
        exact batch_sound _ _ _ block51 (by omega) (by omega)
      by_cases h54 : i < 110592
      ·
        by_cases h53 : i < 108544
        ·
          exact batch_sound _ _ _ block52 (by omega) (by omega)
        exact batch_sound _ _ _ block53 (by omega) (by omega)
      by_cases h55 : i < 112640
      ·
        exact batch_sound _ _ _ block54 (by omega) (by omega)
      exact batch_sound _ _ _ block55 (by omega) (by omega)
    by_cases h60 : i < 122880
    ·
      by_cases h58 : i < 118784
      ·
        by_cases h57 : i < 116736
        ·
          exact batch_sound _ _ _ block56 (by omega) (by omega)
        exact batch_sound _ _ _ block57 (by omega) (by omega)
      by_cases h59 : i < 120832
      ·
        exact batch_sound _ _ _ block58 (by omega) (by omega)
      exact batch_sound _ _ _ block59 (by omega) (by omega)
    by_cases h62 : i < 126976
    ·
      by_cases h61 : i < 124928
      ·
        exact batch_sound _ _ _ block60 (by omega) (by omega)
      exact batch_sound _ _ _ block61 (by omega) (by omega)
    by_cases h63 : i < 129024
    ·
      exact batch_sound _ _ _ block62 (by omega) (by omega)
    exact batch_sound _ _ _ block63 (by omega) (by omega)
  by_cases h96 : i < 196608
  ·
    by_cases h80 : i < 163840
    ·
      by_cases h72 : i < 147456
      ·
        by_cases h68 : i < 139264
        ·
          by_cases h66 : i < 135168
          ·
            by_cases h65 : i < 133120
            ·
              exact batch_sound _ _ _ block64 (by omega) (by omega)
            exact batch_sound _ _ _ block65 (by omega) (by omega)
          by_cases h67 : i < 137216
          ·
            exact batch_sound _ _ _ block66 (by omega) (by omega)
          exact batch_sound _ _ _ block67 (by omega) (by omega)
        by_cases h70 : i < 143360
        ·
          by_cases h69 : i < 141312
          ·
            exact batch_sound _ _ _ block68 (by omega) (by omega)
          exact batch_sound _ _ _ block69 (by omega) (by omega)
        by_cases h71 : i < 145408
        ·
          exact batch_sound _ _ _ block70 (by omega) (by omega)
        exact batch_sound _ _ _ block71 (by omega) (by omega)
      by_cases h76 : i < 155648
      ·
        by_cases h74 : i < 151552
        ·
          by_cases h73 : i < 149504
          ·
            exact batch_sound _ _ _ block72 (by omega) (by omega)
          exact batch_sound _ _ _ block73 (by omega) (by omega)
        by_cases h75 : i < 153600
        ·
          exact batch_sound _ _ _ block74 (by omega) (by omega)
        exact batch_sound _ _ _ block75 (by omega) (by omega)
      by_cases h78 : i < 159744
      ·
        by_cases h77 : i < 157696
        ·
          exact batch_sound _ _ _ block76 (by omega) (by omega)
        exact batch_sound _ _ _ block77 (by omega) (by omega)
      by_cases h79 : i < 161792
      ·
        exact batch_sound _ _ _ block78 (by omega) (by omega)
      exact batch_sound _ _ _ block79 (by omega) (by omega)
    by_cases h88 : i < 180224
    ·
      by_cases h84 : i < 172032
      ·
        by_cases h82 : i < 167936
        ·
          by_cases h81 : i < 165888
          ·
            exact batch_sound _ _ _ block80 (by omega) (by omega)
          exact batch_sound _ _ _ block81 (by omega) (by omega)
        by_cases h83 : i < 169984
        ·
          exact batch_sound _ _ _ block82 (by omega) (by omega)
        exact batch_sound _ _ _ block83 (by omega) (by omega)
      by_cases h86 : i < 176128
      ·
        by_cases h85 : i < 174080
        ·
          exact batch_sound _ _ _ block84 (by omega) (by omega)
        exact batch_sound _ _ _ block85 (by omega) (by omega)
      by_cases h87 : i < 178176
      ·
        exact batch_sound _ _ _ block86 (by omega) (by omega)
      exact batch_sound _ _ _ block87 (by omega) (by omega)
    by_cases h92 : i < 188416
    ·
      by_cases h90 : i < 184320
      ·
        by_cases h89 : i < 182272
        ·
          exact batch_sound _ _ _ block88 (by omega) (by omega)
        exact batch_sound _ _ _ block89 (by omega) (by omega)
      by_cases h91 : i < 186368
      ·
        exact batch_sound _ _ _ block90 (by omega) (by omega)
      exact batch_sound _ _ _ block91 (by omega) (by omega)
    by_cases h94 : i < 192512
    ·
      by_cases h93 : i < 190464
      ·
        exact batch_sound _ _ _ block92 (by omega) (by omega)
      exact batch_sound _ _ _ block93 (by omega) (by omega)
    by_cases h95 : i < 194560
    ·
      exact batch_sound _ _ _ block94 (by omega) (by omega)
    exact batch_sound _ _ _ block95 (by omega) (by omega)
  by_cases h112 : i < 229376
  ·
    by_cases h104 : i < 212992
    ·
      by_cases h100 : i < 204800
      ·
        by_cases h98 : i < 200704
        ·
          by_cases h97 : i < 198656
          ·
            exact batch_sound _ _ _ block96 (by omega) (by omega)
          exact batch_sound _ _ _ block97 (by omega) (by omega)
        by_cases h99 : i < 202752
        ·
          exact batch_sound _ _ _ block98 (by omega) (by omega)
        exact batch_sound _ _ _ block99 (by omega) (by omega)
      by_cases h102 : i < 208896
      ·
        by_cases h101 : i < 206848
        ·
          exact batch_sound _ _ _ block100 (by omega) (by omega)
        exact batch_sound _ _ _ block101 (by omega) (by omega)
      by_cases h103 : i < 210944
      ·
        exact batch_sound _ _ _ block102 (by omega) (by omega)
      exact batch_sound _ _ _ block103 (by omega) (by omega)
    by_cases h108 : i < 221184
    ·
      by_cases h106 : i < 217088
      ·
        by_cases h105 : i < 215040
        ·
          exact batch_sound _ _ _ block104 (by omega) (by omega)
        exact batch_sound _ _ _ block105 (by omega) (by omega)
      by_cases h107 : i < 219136
      ·
        exact batch_sound _ _ _ block106 (by omega) (by omega)
      exact batch_sound _ _ _ block107 (by omega) (by omega)
    by_cases h110 : i < 225280
    ·
      by_cases h109 : i < 223232
      ·
        exact batch_sound _ _ _ block108 (by omega) (by omega)
      exact batch_sound _ _ _ block109 (by omega) (by omega)
    by_cases h111 : i < 227328
    ·
      exact batch_sound _ _ _ block110 (by omega) (by omega)
    exact batch_sound _ _ _ block111 (by omega) (by omega)
  by_cases h120 : i < 245760
  ·
    by_cases h116 : i < 237568
    ·
      by_cases h114 : i < 233472
      ·
        by_cases h113 : i < 231424
        ·
          exact batch_sound _ _ _ block112 (by omega) (by omega)
        exact batch_sound _ _ _ block113 (by omega) (by omega)
      by_cases h115 : i < 235520
      ·
        exact batch_sound _ _ _ block114 (by omega) (by omega)
      exact batch_sound _ _ _ block115 (by omega) (by omega)
    by_cases h118 : i < 241664
    ·
      by_cases h117 : i < 239616
      ·
        exact batch_sound _ _ _ block116 (by omega) (by omega)
      exact batch_sound _ _ _ block117 (by omega) (by omega)
    by_cases h119 : i < 243712
    ·
      exact batch_sound _ _ _ block118 (by omega) (by omega)
    exact batch_sound _ _ _ block119 (by omega) (by omega)
  by_cases h124 : i < 253952
  ·
    by_cases h122 : i < 249856
    ·
      by_cases h121 : i < 247808
      ·
        exact batch_sound _ _ _ block120 (by omega) (by omega)
      exact batch_sound _ _ _ block121 (by omega) (by omega)
    by_cases h123 : i < 251904
    ·
      exact batch_sound _ _ _ block122 (by omega) (by omega)
    exact batch_sound _ _ _ block123 (by omega) (by omega)
  by_cases h126 : i < 258048
  ·
    by_cases h125 : i < 256000
    ·
      exact batch_sound _ _ _ block124 (by omega) (by omega)
    exact batch_sound _ _ _ block125 (by omega) (by omega)
  by_cases h127 : i < 260096
  ·
    exact batch_sound _ _ _ block126 (by omega) (by omega)
  by_cases h128 : i < 262144
  ·
    exact batch_sound _ _ _ block127 (by omega) (by omega)
  have : i = 262144 := by omega
  subst i
  decide +kernel
end L3.Table
