import StabilityProofs.Peak.PortNorm
import StabilityProofs.Peak.Example

namespace Peak.G1

/-- Two disturbance inputs and an offset per nonlinearity, in the norm formulation. -/
theorem offset_margin {κ : ℝ} (hk : 0 < κ) :
    UniformOffset Andrey.impulse κ ↔ κ < 73/34 := by
  rw [offset_iff hk (by rfl) Andrey.summable_impulse,
    ← absolute_iff hk Andrey.summable_impulse,Andrey.physical_margin hk]
end Peak.G1
