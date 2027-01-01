import SliceMultiReading
import SliceMultiTransportEvent

/-! # The inverse metric read directly on a dressed section -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Reading
open Pair Sample
open Sample.Binary (weights site coord pulse_slope)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : Surface → Surface} {S : Finset X} {f : Frame} {R : Surface}
  (F : Bool → Frame) (P : Op E) (h t : ℝ) (i k : Fin 3)
open Dressed
open Quantum.TorusUnitary (Path)
variable [CompleteSpace E] (A : Path E) (T : Surface → ℝ)

/-- Multiply a dressed section by the measured displacement. -/
def displace (t : ℝ) (i : Fin 3)
    (Ψ : ↥(space A h T (chart F false) site)) : ↥(space A h T (chart F false) site) :=
  let e := dress A h T (chart F false) site
  e (mark i (horizontal t) (by simp [site]) (e.symm Ψ))

theorem displace_apply (Ψ : ↥(space A h T (chart F false) site)) (Y : Surface) :
    (displace F h A T t i Ψ).val Y = ((Y 0).2 i - (horizontal t 0).2 i) • Ψ.val Y := by
  simp only [displace,dress_apply,mark,undress_apply,reading,component_space]
  rw [← Complex.coe_smul,map_smul,A.U_inverse,Complex.coe_smul]

/-- Only two normal advances and a spatial coordinate are used here. -/
def measured (t : ℝ) (i k : Fin 3) (Ψ : ↥(space A h T (chart F false) site)) : E :=
  let N := Transport.gen F false (weights P) h A T (regular_one site) (regular_zero site)
  let M := Transport.gen F false (weights P) h A T
    (regular_pulse site (k,false)) (regular_zero site)
  ((h:ℂ)^2)⁻¹ • (((N*M-M*N) (displace F h A T t i Ψ)).val (horizontal t))

theorem extract (hp : P*P = P) (hh : h ≠ 0)
    (hg : Good (chart F false) site (horizontal t))
    (Ψ : ↥(space A h T (chart F false) site)) :
    measured F P h A T t i k Ψ =
      Transport.rotate h A (T (horizontal t)) (predicted F P t i k)
        (Ψ.val (horizontal t)) := by
  dsimp only [measured]
  rw [Transport.hypersurface _ _ _ _ _ _ _ _ _ _ (Transport.binary hp)]
  rw [Transport.raised,LinearEquiv.conj_apply_apply]
  dsimp only [displace]
  rw [LinearEquiv.symm_apply_apply,dress_apply,on_mark F P h t i k hg,
    map_smul,inv_smul_smul₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))]
  rfl
#print axioms displace_apply
#print axioms extract

end Multi.Reading

end ADM.Slice
