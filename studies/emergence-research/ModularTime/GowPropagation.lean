import ModularTime.GowDrift

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
namespace Moments

theorem transport (m : Moments h) (p : 0 < s) (r : 0 < t)
    (u : cost s t*h^3 ≤ 1) :
    m.excess t ≤ 2*m.excess s + 2*(cost s t)^2*h^6 := by
  have l := lt_min p r
  have c : ContinuousOn (fun z => |m.R z|) (slab s t) :=
    fun z hz => (m.dr z (l.trans_le hz.1)).continuousAt.abs.continuousWithinAt
  obtain ⟨z,hz,b⟩ := isCompact_Icc.exists_isMaxOn ⟨s,left_end s t⟩ c
  have cap (w : ℝ) (v : w ∈ slab s t) : |m.R w| ≤ |m.R z| := b v
  have g := l.trans_le hz.1
  have a : 0 ≤ cost s t*h^3 := (mul_pos (cost_pos p r) (pow_pos m.hp _)).le
  have i := absorb (X:=|m.R z|) (m.nonnegative g) a u
    (by rw [sq_abs,excess,sub_add_cancel]; exact m.cross g)
  linarith only [i,m.variation p r hz cap,m.variation p r (right_end s t) cap]

end Moments
end ModularTime.Gowdy

