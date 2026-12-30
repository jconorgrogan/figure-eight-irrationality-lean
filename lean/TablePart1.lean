import TableCore
namespace L3.Table
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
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
end L3.Table
