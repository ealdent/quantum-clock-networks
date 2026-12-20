import Formal.ClockHiddenBitBlock

/-!
Certify both parts for the preparation energy and for the complete
law. The witness is divided by the coupling only in the second proof.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Spectrum
namespace Block
variable (D : Block F K P e)

omit [Fintype X] in
theorem part (u : p2 t = 0) (p : slope t ≠ 0) :
    Part K t D.bright (D.component t) :=
  ⟨D.eigen_at u,_,D.remainder p⟩

omit [Fintype X] in
theorem at_free (f : Flags → ℂ) (z : ℂ) :
    Eigen F e (z • D.put f) := by
  rw [Eigen,map_smul,D.free,smul_comm]

omit [Fintype X] in
theorem full {a : ℝ} (h : a ≠ 0) (u : p2 t = 0) (p : slope t ≠ 0) :
    Part (F+(a:ℂ) • K) (e+a*t) D.bright (D.component t) := by
  have m : Eigen F e (D.component t) := D.at_free _ _
  have l : Eigen F e (D.witness t) := D.at_free _ _
  constructor
  · rw [Eigen,LinearMap.add_apply,LinearMap.smul_apply,m,D.eigen_at u,smul_smul,
      ← add_smul,Complex.ofReal_add,Complex.ofReal_mul]
  refine ⟨(a:ℂ)⁻¹ • D.witness t,?_⟩
  rw [map_smul,smul_comm ((e+a*t:ℝ):ℂ),← smul_sub,
    LinearMap.add_apply,LinearMap.smul_apply,l,Complex.ofReal_add,Complex.ofReal_mul,
    add_smul,add_sub_add_left_eq_sub,← smul_smul,← smul_sub,D.remainder p,
    inv_smul_smul₀ (by exact_mod_cast h)]
end Block

end ClockNetwork.HiddenBit
