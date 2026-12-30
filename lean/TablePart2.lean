import TableCore
namespace L3.Table
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
theorem block32 : batch 65536 2048 = true := by decide +kernel
theorem block33 : batch 67584 2048 = true := by decide +kernel
theorem block34 : batch 69632 2048 = true := by decide +kernel
theorem block35 : batch 71680 2048 = true := by decide +kernel
theorem block36 : batch 73728 2048 = true := by decide +kernel
theorem block37 : batch 75776 2048 = true := by decide +kernel
theorem block38 : batch 77824 2048 = true := by decide +kernel
theorem block39 : batch 79872 2048 = true := by decide +kernel
theorem block40 : batch 81920 2048 = true := by decide +kernel
theorem block41 : batch 83968 2048 = true := by decide +kernel
theorem block42 : batch 86016 2048 = true := by decide +kernel
theorem block43 : batch 88064 2048 = true := by decide +kernel
theorem block44 : batch 90112 2048 = true := by decide +kernel
theorem block45 : batch 92160 2048 = true := by decide +kernel
theorem block46 : batch 94208 2048 = true := by decide +kernel
theorem block47 : batch 96256 2048 = true := by decide +kernel
end L3.Table
