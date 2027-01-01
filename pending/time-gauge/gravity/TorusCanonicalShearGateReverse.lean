import TorusCanonicalShearGateMirror

/-! # Exact exchange of two physical kicks with the same waves -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}

namespace Synthesis
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Ports)
open ADM.Slice.Pair (Op)

variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}

open Regraph (cat cat_norm contrast visibility bright_eq)
open ADM.Slice.Branch.Coherent (select select_projection select_born)
variable {x y : ↥neutral}

open ADM.Slice.Branch (normalized normalized_unit)
open ADM.Slice.Branch.Coherent (align align_unit align_inner align_orthogonal half_scale)
variable {x' y' : ↥neutral}

theorem mirror_physical (j : Fin 5) (J : Reserve E) (R : ℕ) (v : Fock.Space) :
    mirror j (J.physical R v) = J.physical R v := by
  have hb (μ : Multiset WaveMode) :
      mirror j (J.physical R (waveBasis μ)) = J.physical R (waveBasis μ) := by
    rw [waveBasis_apply,physical_ket]
    apply Subtype.ext
    refine lp.ext (funext fun ν => ?_)
    rw [mirror_apply,ket_apply]
    split
    · subst ν
      have hi : Sum.inl j ∉ occupation J R μ := by
        intro hj
        obtain ⟨_,_,_,h⟩ := occupation_inside J R μ (Finset.Subset.refl _) _ hj
        cases h
      rw [Multiset.count_eq_zero_of_notMem hi,pow_zero,one_mul]
    · exact mul_zero _
  have hv := (J.physical R).toContinuousLinearMap.hasSum (waveBasis.hasSum_repr v)
  exact ((mirror j).hasSum hv).unique (hv.congr_fun fun μ => by
    simp only [LinearIsometry.coe_toContinuousLinearMap,map_smul,hb])

theorem mirror_pulse (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    mirror j * pulse a ρ j h p = pulse a ρ j h (-p) * mirror j := by
  rw [pulse_eq_kick,pulse_eq_kick,kick_intertwine _ (mirror_meter a ρ j h)]
  simp only [kick,mul_neg,neg_div,Complex.ofReal_neg,neg_smul,smul_neg]

theorem pulse_prod (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p q : ℝ) :
    pulse a ρ j h p * pulse a ρ j h q = pulse a ρ j h (p+q) := by
  rw [pulse_eq_kick,pulse_eq_kick,pulse_eq_kick,← kick_add,mul_add,add_div]

/-- The axis is specified by the sum of the two preparation kicks. -/
def reverseAt (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) :=
  pulse a ρ j h b * mirror j

theorem reverse_unit (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) :
    reverseAt a ρ j h b ∈ unitary End :=
  (unitary End).mul_mem (pulse_unitary a ρ j h b) (mirror_unit j)

theorem reverse_sq (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) :
    reverseAt a ρ j h b * reverseAt a ρ j h b = 1 := by
  rw [reverseAt,← mul_assoc,mul_assoc (pulse _ _ _ _ _),mirror_pulse,
    ← mul_assoc,pulse_prod,add_neg_cancel,ADM.Slice.Kick.pulse_zero,one_mul,mirror_sq]

theorem reverse_pre (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h b p : ℝ) (v : Fock.Space) :
    reverseAt a ρ j h b (pre J R a ρ j p h v) = pre J R a ρ j (b-p) h v := by
  rw [reverseAt,pre_apply,pre_apply,← ContinuousLinearMap.mul_apply,
    mul_assoc,mirror_pulse,← mul_assoc,pulse_prod,ContinuousLinearMap.mul_apply,
    mirror_physical,sub_eq_add_neg]

#print axioms mirror_physical
#print axioms reverse_sq
#print axioms reverse_pre
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
