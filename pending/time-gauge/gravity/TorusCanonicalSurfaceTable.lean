import TorusCanonicalSurfaceProgram
import TorusCanonicalSurfaceExchange

/-! # Literally finite input arrays for the neutral graph experiment -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open scoped Classical

variable (P : Apparatus ρ w D) (h : ℝ)

/-- The finite signed alphabet of a run. -/
def modes : Finset Fock.Mode := alphabet (D.labels (P.level h))
abbrev Table := ↥(modes P h) → ℂ

def load (q : Source) : Table P h := fun k => q.array k.val

def zeroExtend (A : Table P h) (k : Fock.Mode) : ℂ :=
  if hk : k ∈ modes P h then A ⟨k,hk⟩ else 0

def tableKick (n : ℕ) (A : Table P h) (l : ℝ) : End :=
  kick l (program P n h (zeroExtend P h A)).val

theorem tableKick_eq (q : Source) (n : ℕ) (l : ℝ) :
    tableKick P h n (load P h q) l = (fire P q n h l).val := by
  have ha : program P n h (zeroExtend P h (load P h q)) = program P n h q.array := by
    refine program_congr P n h (fun k hk => ?_)
    rw [zeroExtend,dif_pos (show k ∈ modes P h from hk)]
    rfl
  rw [tableKick,ha,program_eq]
  rfl

/-- The two finite signed tables, two strengths, chart and cutoffs specify
the effects. There is no input encoding or embedding in this definition. -/
def tablePOVM (n : ℕ) (A B : Table P h) (r v : ℝ) : Fin 2 → End :=
  Causal.effect (tableKick P h n A r) (tableKick P h n B v) Complex.I

theorem tablePOVM_eq (b : Trial) (n : ℕ) (r : ℝ) :
    tablePOVM P h n (load P h b.detector) (load P h b.standard) r b.strength =
      effect P b n h r := by
  rw [tablePOVM,tableKick_eq,tableKick_eq]
  rfl


#print axioms tableKick_eq
#print axioms tablePOVM_eq
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
