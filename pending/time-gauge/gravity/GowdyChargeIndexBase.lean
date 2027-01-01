import GowdyVolumeUVModeGlobal

/-! # Finite occupations and globally neutral integer charges -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged

abbrev Pattern := ℕ →₀ ℕ × ℕ
abbrev Profile := ℕ →₀ ℤ
abbrev Levels := ℕ →₀ ℕ

def total (m : Profile) : ℤ := ∑ i ∈ m.support, ((i : ℤ) + 1) * m i

abbrev Neutral := {m : Profile // total m = 0}
abbrev Physical := {p : Pattern // Mode.momentum p.support p = 0}

#print axioms Pattern
#print axioms Profile
#print axioms Levels
#print axioms total
#print axioms Neutral
#print axioms Physical

end ADM.Gowdy.VolumeUV.Charged
