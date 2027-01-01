import TorusCanonicalAutonomousPath
/-! # Changing the root input register without changing any causal controls -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}

abbrev Wiring {ι : Type} (A : ι → Type) [∀ i, Fintype (A i)] :=
  ∀ i, Bank (A i) ≃ₗᵢ[ℂ] Bank (A i)

def relink (W : Wiring A) (e : Link A) : Link A :=
  ⟨e.src,e.dst,(W e.dst).toLinearIsometry.comp
    (e.gate.comp (W e.src).symm.toLinearIsometry)⟩

def rewire (W : Wiring A) (m : Program A κ) : Program A κ where
  root := m.root
  link i := relink W (m.link i)
  reach := m.reach

def reroute (W : Wiring A) (V : Pathway A) : Pathway A :=
  fun i => (W i).toLinearIsometry.comp (V i)

omit [Fintype ι] in
theorem Solves.rewire (hv : Solves m V) (W : Wiring A) :
    Solves (rewire W m) (reroute W V) where
  onto := fun y => by
    obtain ⟨x,hx⟩ := hv.onto ((W m.root).symm y)
    refine ⟨x,?_⟩
    change W m.root (V m.root x) = y
    rw [hx,LinearIsometryEquiv.apply_symm_apply]
  next e x := by
    let i := (m.link e).src
    let j := (m.link e).dst
    change W j (V j x) = W j ((m.link e).gate ((W i).symm (W i (V i x))))
    rw [LinearIsometryEquiv.symm_apply_apply,hv.next e]

omit [Fintype ι] in
theorem Route.rewire (h : Route m idx) (W : Wiring A) : Route (rewire W m) idx := by
  refine ⟨h.1,fun j => ?_⟩
  exact h.2 j

def blankEquiv : System ≃ₗᵢ[ℂ] Bank Unit where
  toFun x := WithLp.toLp 2 fun _ => x
  invFun y := y ()
  left_inv x := rfl
  right_inv y := PiLp.ext fun _ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
    rfl

#print axioms Solves.rewire
#print axioms Route.rewire
#print axioms blankEquiv

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
