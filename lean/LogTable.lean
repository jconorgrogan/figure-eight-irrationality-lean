import Std

namespace L3.Table
def T : Nat := 65536
def U : Nat := 1000000000000000

/-- Exactly the integer loop in init(), with p in units of 1/U. -/
def loop (a p j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*p/j + loop a (p*a/U*a/U) (j+2) n
def tb (i : Nat) : Nat :=
  let a := i*U/(2*T+i)
  loop a a 1 20

/-- Common multiple of the odd denominators through 39. -/
def M : Nat := 319830986772877770815625
def scaled (x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => scaled x y n * y * y + (2*M/(2*n+1))*x^(2*n+1)

def check (i : Nat) : Bool :=
  let y := 2*T+i
  let s := scaled i y 20 * y * y
  let d := M*y^41
  decide (tb i * d ≤ U*s) && decide (U*(s+3*M*i^41) ≤ (tb i+14)*d)

def batch (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => check (start+n) && batch start n

set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

theorem batch_sound (a n i : Nat) (h : batch a n = true) (lo : a ≤ i) (hi : i < a+n) :
    check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : i = a+n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

theorem block0 : batch 0 2048 = true := by decide +kernel
theorem block1 : batch 2048 2048 = true := by decide +kernel
theorem block2 : batch 4096 2048 = true := by decide +kernel
theorem block3 : batch 6144 2048 = true := by decide +kernel
theorem block4 : batch 8192 2048 = true := by decide +kernel
theorem block5 : batch 10240 2048 = true := by decide +kernel
theorem block6 : batch 12288 2048 = true := by decide +kernel
theorem block7 : batch 14336 2048 = true := by decide +kernel
theorem block8 : batch 16384 2048 = true := by decide +kernel
theorem block9 : batch 18432 2048 = true := by decide +kernel
theorem block10 : batch 20480 2048 = true := by decide +kernel
theorem block11 : batch 22528 2048 = true := by decide +kernel
theorem block12 : batch 24576 2048 = true := by decide +kernel
theorem block13 : batch 26624 2048 = true := by decide +kernel
theorem block14 : batch 28672 2048 = true := by decide +kernel
theorem block15 : batch 30720 2048 = true := by decide +kernel
theorem block16 : batch 32768 2048 = true := by decide +kernel
theorem block17 : batch 34816 2048 = true := by decide +kernel
theorem block18 : batch 36864 2048 = true := by decide +kernel
theorem block19 : batch 38912 2048 = true := by decide +kernel
theorem block20 : batch 40960 2048 = true := by decide +kernel
theorem block21 : batch 43008 2048 = true := by decide +kernel
theorem block22 : batch 45056 2048 = true := by decide +kernel
theorem block23 : batch 47104 2048 = true := by decide +kernel
theorem block24 : batch 49152 2048 = true := by decide +kernel
theorem block25 : batch 51200 2048 = true := by decide +kernel
theorem block26 : batch 53248 2048 = true := by decide +kernel
theorem block27 : batch 55296 2048 = true := by decide +kernel
theorem block28 : batch 57344 2048 = true := by decide +kernel
theorem block29 : batch 59392 2048 = true := by decide +kernel
theorem block30 : batch 61440 2048 = true := by decide +kernel
theorem block31 : batch 63488 2048 = true := by decide +kernel

theorem exhaustive (i : Nat) (hi : i ≤ T) : check i = true := by
  unfold T at hi
  by_cases h0 : i < 2048
  · exact batch_sound _ _ _ block0 (by omega) h0
  by_cases h1 : i < 4096
  · exact batch_sound _ _ _ block1 (by omega) h1
  by_cases h2 : i < 6144
  · exact batch_sound _ _ _ block2 (by omega) h2
  by_cases h3 : i < 8192
  · exact batch_sound _ _ _ block3 (by omega) h3
  by_cases h4 : i < 10240
  · exact batch_sound _ _ _ block4 (by omega) h4
  by_cases h5 : i < 12288
  · exact batch_sound _ _ _ block5 (by omega) h5
  by_cases h6 : i < 14336
  · exact batch_sound _ _ _ block6 (by omega) h6
  by_cases h7 : i < 16384
  · exact batch_sound _ _ _ block7 (by omega) h7
  by_cases h8 : i < 18432
  · exact batch_sound _ _ _ block8 (by omega) h8
  by_cases h9 : i < 20480
  · exact batch_sound _ _ _ block9 (by omega) h9
  by_cases h10 : i < 22528
  · exact batch_sound _ _ _ block10 (by omega) h10
  by_cases h11 : i < 24576
  · exact batch_sound _ _ _ block11 (by omega) h11
  by_cases h12 : i < 26624
  · exact batch_sound _ _ _ block12 (by omega) h12
  by_cases h13 : i < 28672
  · exact batch_sound _ _ _ block13 (by omega) h13
  by_cases h14 : i < 30720
  · exact batch_sound _ _ _ block14 (by omega) h14
  by_cases h15 : i < 32768
  · exact batch_sound _ _ _ block15 (by omega) h15
  by_cases h16 : i < 34816
  · exact batch_sound _ _ _ block16 (by omega) h16
  by_cases h17 : i < 36864
  · exact batch_sound _ _ _ block17 (by omega) h17
  by_cases h18 : i < 38912
  · exact batch_sound _ _ _ block18 (by omega) h18
  by_cases h19 : i < 40960
  · exact batch_sound _ _ _ block19 (by omega) h19
  by_cases h20 : i < 43008
  · exact batch_sound _ _ _ block20 (by omega) h20
  by_cases h21 : i < 45056
  · exact batch_sound _ _ _ block21 (by omega) h21
  by_cases h22 : i < 47104
  · exact batch_sound _ _ _ block22 (by omega) h22
  by_cases h23 : i < 49152
  · exact batch_sound _ _ _ block23 (by omega) h23
  by_cases h24 : i < 51200
  · exact batch_sound _ _ _ block24 (by omega) h24
  by_cases h25 : i < 53248
  · exact batch_sound _ _ _ block25 (by omega) h25
  by_cases h26 : i < 55296
  · exact batch_sound _ _ _ block26 (by omega) h26
  by_cases h27 : i < 57344
  · exact batch_sound _ _ _ block27 (by omega) h27
  by_cases h28 : i < 59392
  · exact batch_sound _ _ _ block28 (by omega) h28
  by_cases h29 : i < 61440
  · exact batch_sound _ _ _ block29 (by omega) h29
  by_cases h30 : i < 63488
  · exact batch_sound _ _ _ block30 (by omega) h30
  by_cases h31 : i < 65536
  · exact batch_sound _ _ _ block31 (by omega) h31
  have : i = 65536 := by omega
  subst i
  decide +kernel
end L3.Table
