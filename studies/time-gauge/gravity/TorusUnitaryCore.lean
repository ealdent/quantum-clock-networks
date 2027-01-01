import TorusUnitaryCoreLocal
import TorusUnitaryPatch

/-! # An approximation theorem for non-autonomous unbounded generators. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Core
attribute [local instance] Path.realE
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a M d : ℝ} {l : Filter ι}

variable {D : Scale E a} {A : ι → Path E} {κ : ι → ℝ}

theorem local_cauchy (ha : Agrees D A κ l) (x : E) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p in l ×ˢ l, ∀ s t, |s| ≤ a → |t| ≤ a → |t-s| ≤ radius D →
      ‖(A p.1).U (κ p.1) s t x - (A p.2).U (κ p.2) s t x‖ < ε := by
  obtain ⟨n,y,hy,he'⟩ := D.dense x (ε/4) (by positivity)
  filter_upwards [near ha hy (half_pos he)] with p hp s t hs ht hd
  have hz := hp s t hs ht hd
  let F := (A p.1).U (κ p.1) s t
  let G := (A p.2).U (κ p.2) s t
  have h1 := norm_sub_le_norm_sub_add_norm_sub (F x) (F y) (G x)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (F y) (G y) (G x)
  rw [←map_sub,show ‖F (x-y)‖ = ‖x-y‖ from Path.U_norm ..] at h1
  rw [←map_sub,show ‖G (y-x)‖ = ‖y-x‖ from Path.U_norm ..,norm_sub_rev y] at h2
  change ‖F y - G y‖ < _ at hz
  change ‖F x - G x‖ < _
  linarith only [h1,h2,hz,he']

def family (A : ι → Path E) (κ : ι → ℝ) (i : ι) (s t : ℝ) :=
  (A i).evolve (κ i) s t

/-- A unitary limit follows from agreement on bounded particle sectors.
There is no hypothesis on the convergence of high-occupation output tails. -/
theorem build [l.NeBot] (ha : Agrees D A κ l) :
    Nonempty (Limit (family A κ) l a) := by
  refine patch _ ?_ ?_ ⟨radius D,radius_pos D,local_cauchy ha⟩
  · intro i r s t x
    exact congrArg (fun T : E →L[ℂ] E => T x) ((A i).U_mul (κ i) r s t)
  · intro i x
    exact ((A i).U_joint (κ i)).clm_apply continuous_const
#print axioms local_cauchy
#print axioms build

end Core

end ADM.Quantum.TorusUnitary
