import TorusCanonicalSurfaceTable

/-! # Every finite table, even a rounded one, gives a true binary POVM -/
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
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.WaveSharp.Particles (amp)
open Fock (incl embed slots WaveMode)
open Fock.Convention (convert V VCore packet packet_sum packet_zero)
open Fock.Bounded (project project_entry)
open AntiWick (basis basis_left)

variable (P : Apparatus ρ w D) (h : ℝ) (n : ℕ) (A : Table P h)

theorem table_sum : Summable (fun k => ‖zeroExtend P h A k‖ ^ 2) := by
  refine summable_of_ne_finset_zero (s := modes P h) (fun k hk => ?_)
  simp [zeroExtend,hk]

theorem table_zero (i : Fin 2) : zeroExtend P h A (0,i) = 0 :=
  dif_neg (fun hk => alphabet_ne hk rfl)

def tableField : Device :=
  Fock.Bounded.B n (zeroExtend P h A) (table_sum P h A) (table_zero P h A)

theorem tableField_entry (μ ν : Multiset WaveMode) :
    ⟪waveBasis μ,convert (tableField P h n A) (waveBasis ν)⟫_ℂ =
      entry (zeroExtend P h A) n μ ν := by
  rw [Fock.Convention.convert_eq,tableField,Fock.Bounded.B_apply,
    ← Fock.Convention.VCore_embed,turn_clip,Fock.Convention.V_field,turn_clip,
    LinearIsometryEquiv.apply_symm_apply,← incl.inner_map_map,waveBasis_apply μ,
    Fock.tower_basis,basis_left,project_entry,entry]
  split
  · exact field_eq (Fock.Convention.packet (zeroExtend P h A))
      (packet_sum (table_sum P h A)) n (slots μ) ν
  rfl

theorem table_eq : program P n h (zeroExtend P h A) = P.fixed h (tableField P h n A) := by
  unfold Apparatus.fixed Apparatus.encoded
  rw [Stationary.carrierOp_letters]
  simp only [tableField_entry]
  rfl

theorem table_sa : IsSelfAdjoint (program P n h (zeroExtend P h A)).val := by
  rw [table_eq]
  exact P.fixed_self h (Fock.Bounded.B_sa n (table_sum P h A) (table_zero P h A))

theorem table_unitary (l : ℝ) : tableKick P h n A l ∈ unitary End :=
  kick_unitary l (table_sa P h n A)

theorem table_povm (B : Table P h) (r v : ℝ) :
    Pair.Sample.IsPOVM (tablePOVM P h n A B r v) :=
  Causal.order_povm (table_unitary P h n A r) (table_unitary P h n B v) Complex.norm_I

#print axioms table_sa
#print axioms table_povm
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
