import Direction.Effects

-- ClockBinaryStatesMatrix.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}

abbrev Mat (X : Type) := Matrix X X ℂ

structure State (ρ : Mat X) : Prop where
  positive : ρ.PosSemidef
  normalized : ρ.trace = 1

def ray (u : X → ℂ) : Mat X := Matrix.vecMulVec u (star u)

theorem ray_psd (u : X → ℂ) : (ray u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem trace_ray (u : X → ℂ) : (ray u).trace = (weight u:ℂ) := by
  rw [ray,Matrix.trace_vecMulVec,dotProduct_comm,← dot_self]
  rfl

theorem ray_prob (E : Operator X) (u : X → ℂ) :
    (LinearMap.toMatrix' E * ray u).trace = dot u (E u) := by
  rw [ray,Matrix.mul_vecMulVec,LinearMap.toMatrix'_mulVec,Matrix.trace_vecMulVec,
    dotProduct_comm]
  rfl

end ClockNetwork.BinaryStates
end

-- ClockBinaryStatesBorn.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}

def probability (E : Operator X) (ρ : Mat X) :=
  (LinearMap.toMatrix' E * ρ).trace.re

theorem prob_ray (E : Operator X) (u : X → ℂ) : probability E (ray u) = mean E u := by
  rw [probability,ray_prob,mean]

end ClockNetwork.BinaryStates
end

-- ClockProgramTrace.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

theorem rays {A : Mat X} (h : A.PosSemidef) :
    ∃ v : X → X → ℂ, A = ∑ i, ray (v i) := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i x => star (B i x),?_⟩
  ext i j
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.sum_apply,ray,Matrix.vecMulVec_apply]

end ClockNetwork.ProgramPacking
end

-- ClockEnergyShellSum.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}

def UnitPhases (φ : K → ℂ) := ∀ i, ‖φ i‖ = 1

omit [Fintype K] in
theorem unit_cancel (p : UnitPhases φ) (i : K) : φ i * conj (φ i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p i,one_pow,Complex.ofReal_one]

end ClockNetwork.EnergyShell
end

-- ClockEnergyShellRead.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}

def rotate (d : Z → ℂ) (σ : Mat Z) : Mat Z :=
  fun i j => d i * σ i j * conj (d j)

end ClockNetwork.EnergyShell
end

-- ClockQuadratureFactor.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

omit [Fintype Z] in
theorem scaled (v : Z → ℂ) (c : ℂ) : ray (c • v) = Complex.normSq c • ray v := by
  ext i j
  change c*v i * conj (c*v j) = Complex.normSq c • (v i * conj (v j))
  rw [map_mul,Complex.real_smul,← Complex.mul_conj]
  ring

end ClockNetwork.Quadrature
end

-- ClockMixedReferenceProduct.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

omit [Fintype X] [Fintype Y] in
theorem tensor_ray (u : X → ℂ) (v : Y → ℂ) :
    ray u ⊗ₖ ray v = ray (product u v) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp [ray,Matrix.vecMulVec_apply,product]
  ring

omit [Fintype X] [Fintype Y] in
theorem tensor_left (u : J → Mat X) (v : Mat Y) :
    (∑ i, u i) ⊗ₖ v = ∑ i, u i ⊗ₖ v := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp [Matrix.sum_apply,sum_mul]

omit [Fintype X] [Fintype Y] in
theorem tensor_right (u : Mat X) (v : J → Mat Y) :
    u ⊗ₖ (∑ i, v i) = ∑ i, u ⊗ₖ v i := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp [Matrix.sum_apply,mul_sum]

theorem sum_prob (T : Operator X) (u : J → Mat X) :
    probability T (∑ i, u i) = ∑ i, probability T (u i) := by
  simp only [probability,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

end ClockNetwork.MixedReference
end

-- ClockExchangeReadCopies.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

open scoped ComplexOrder MatrixOrder

def phase (F : Z → ℝ) (s : ℝ) (i : Z) := ToneRead.spin (F i*s)
def shifted (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := rotate (phase F s) ρ

theorem tensor_state (h : State ρ) (g : State σ) : State (ρ ⊗ₖ σ) := by
  constructor
  · obtain ⟨u,e⟩ := ProgramPacking.rays h.positive
    obtain ⟨v,d⟩ := ProgramPacking.rays g.positive
    rw [e,d,MixedReference.tensor_left]
    apply Matrix.nonneg_iff_posSemidef.mp
    refine sum_nonneg fun i _ => ?_
    rw [MixedReference.tensor_right]
    exact sum_nonneg fun j _ => by rw [MixedReference.tensor_ray];exact (ray_psd _).nonneg
  rw [Matrix.trace_kronecker,h.normalized,g.normalized,one_mul]

end ClockNetwork.ExchangeRead
end

-- ClockExchangeReadMotion.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def angle (F : Z → ℝ) (s : ℝ) (i j : Z) := (F i-F j)*s

omit [Fintype Z] in
theorem entry (F : Z → ℝ) (ρ : Mat Z) (t : ℝ) (i j : Z) :
    shifted F ρ t i j = ToneRead.spin (angle F t i j) * ρ i j := by
  rw [shifted,rotate,phase,phase,angle,sub_mul,sub_eq_add_neg,ToneRead.add,
    ToneRead.conj_spin,mul_right_comm]

end ClockNetwork.ExchangeRead
end

-- ClockExchangeReadConserve.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def tag (d : Z → ℂ) (p : Z × Z) := d p.1 * d p.2

end ClockNetwork.ExchangeRead
end

-- ClockExchangeReadProbability.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def Stationary (H : Z → ℝ) (ρ : Mat Z) := ∀ i j, ρ i j ≠ 0 → H i = H j

end ClockNetwork.ExchangeRead
end
