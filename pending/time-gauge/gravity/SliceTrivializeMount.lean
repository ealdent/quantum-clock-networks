import SliceTrivializeRegular
import SliceTrivializePairs

/-! # Constructing moving representations of given event generators -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {h : ℝ}
  {x y : X} {P Q : X → ℝ} {l : Cov} {B : Surface → Op E} {k : ℂ}

namespace Transport
variable (T : Transport E) {D : V → Readout Ω E}

/-- The inverse change at each surface, relative to the same anchor.
This definition respects noncommutative composition. -/
def out : Transport E := ofGauge (fun A => T.move 0 A)

omit [CompleteSpace E] in
theorem out_forward (A : Surface) (v : E) : T.out.move 0 A v = T.move A 0 v := by
  change T.move 0 0 ((T.move 0 A).symm v) = _
  rw [T.refl,T.reverse]

omit [CompleteSpace E] in
theorem out_backward (A : Surface) (v : E) : T.out.move A 0 v = T.move 0 A v := by
  change T.move 0 A ((T.move 0 0).symm v) = _
  rw [T.reverse,T.refl]

/-- Put a fixed event-indexed meter into surface-dependent coordinates. -/
def mount (D : V → Readout Ω E) (A : Surface) (x : X) : Readout Ω E :=
  T.out.channel A (D (A x))

theorem mount_apply (D : V → Readout Ω E) (A : Surface) (x : X) (p : C(Ω,ℝ)) (v : E) :
    (T.mount D A x).avg p v = T.move A 0 ((D (A x)).avg p (T.move 0 A v)) := by
  change T.out.back A ((D (A x)).avg p) v = _
  rw [back_apply,out_forward,out_backward]

theorem mount_coherent (U : Set Surface) (D : V → Readout Ω E) :
    T.Coherent U (T.mount D) := by
  intro A _ G _ x y hxy p v
  rw [T.mount_apply,T.mount_apply,T.cocycle,T.cocycle,hxy]

theorem event_mount (ha : A ∈ U) (D : V → Readout Ω E) (x : X) (p : C(Ω,ℝ)) :
    (T.event U (T.mount D) (A x)).avg p = (D (A x)).avg p := by
  ext v
  rw [event_apply (T.mount_coherent _ _) ha,T.mount_apply,T.undo,T.undo]

omit [CompleteSpace E] in
theorem out_coord (Ψ : ↥𝒟) (A : Surface) :
    (T.out.coord 𝒟 Ψ).val A = T.move A 0 (Ψ.val A) := by
  rw [coord_apply,out_forward]

omit [CompleteSpace E] in
theorem out_coord_symm (Φ : ↥(T.out.space 𝒟)) :
    ((T.out.coord 𝒟).symm Φ).val = T.pull Φ.val :=
  funext fun A => T.out_backward A _

/-- A fixed-coordinate generator rule gives the intrinsic transported rule
on the actual conjugated invariant domain. -/
theorem mount_rule {S : Surface → Prop} {Z : Surface → Ω → Surface}
    (hK : ∀ (Ψ : ↥𝒟) A, A ∈ U → S A → ∀ p v, Along Ψ.val A (Z A) p v →
      (K Ψ).val A = k • (D (A x)).avg p v + B A (Ψ.val A)) :
    Action T U (T.mount D) x S Z k (fun A => T.out.back A (B A)) (T.out.gen K) := by
  intro Φ A ha hs p v hd
  have h0 : Along ((T.out.coord 𝒟).symm Φ).val A (Z A) p (T.move 0 A v) := by
    rw [T.out_coord_symm]
    exact parallel_iff.mp hd
  rw [T.out.gen_apply,hK _ _ ha hs _ _ h0,map_add,map_smul,
    T.mount_apply,T.out_forward,T.out.coord_symm,T.out.back_apply,T.out_forward]

theorem mount_principal {S : Surface → Prop} {Z : Surface → Ω → Surface}
    (hK : ∀ (Ψ : ↥𝒟) A, A ∈ U → S A → ∀ p v, Along Ψ.val A (Z A) p v →
      (K Ψ).val A = k • (D (A x)).avg p v) :
    Action T U (T.mount D) x S Z k 0 (T.out.gen K) := by
  intro Φ A ha hs p v hd
  have h0 : Along ((T.out.coord 𝒟).symm Φ).val A (Z A) p (T.move 0 A v) := by
    rw [T.out_coord_symm]
    exact parallel_iff.mp hd
  rw [T.out.gen_apply,hK _ _ ha hs _ _ h0,map_smul,T.mount_apply,T.out_forward]
  simp

theorem mount_paired (rp : Events.Paired U F D h) :
    Paired T U F (T.mount D) h := by
  intro x y hxy
  obtain ⟨P,Q,𝒟,K,L,hp,hP,hQ,h₀⟩ := rp x y hxy
  obtain ⟨B,hB⟩ := h₀.first
  obtain ⟨C,hC⟩ := h₀.second
  refine ⟨P,Q,T.out.space 𝒟,T.out.gen K,T.out.gen L,_,_,hp,hP,hQ,?_,
    T.mount_rule hB,T.mount_rule hC,?_⟩
  · intro A ha hs μ ν v
    refine ⟨_,h₀.products A ha hs μ ν v,?_⟩
    funext G
    change T.out.move 0 G (probe x y A μ ν v G) = product T x y A μ ν v G
    rw [out_forward,probe,product,← Complex.coe_smul,map_smul,Complex.coe_smul]
  · rw [← T.out.bracket]
    exact T.out.flat h₀.flat

#print axioms mount_coherent
#print axioms event_mount
#print axioms mount_rule
#print axioms mount_paired
end Transport
end ADM.Slice.Trivialize
