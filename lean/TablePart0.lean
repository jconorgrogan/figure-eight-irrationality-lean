import TableCore
namespace L3.Table
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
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
end L3.Table
