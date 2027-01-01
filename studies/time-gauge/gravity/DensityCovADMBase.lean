import DensityCovComplex

/-! # The Ward identity from the mixed constraint commutator

The substrate can be any complex vector space. The map into an inner
product space need not be injective. For a single transition out of an
invariant state, spatial symmetry is needed only between two such
transitions. No normal-normal commutator is used.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

/-- Axis shifts suffice for the classification. -/
structure System (w : ℝ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  normal : R → Module.End ℂ V
  spatial : Fin 3 → R → Module.End ℂ V
  add : ∀ f g p, normal (f+g) p = normal f p + normal g p
  scale : ∀ (c : ℝ) (f : R) p, normal (c • f) p = (c : ℂ) • normal f p
  bracket : ∀ i h f p, spatial i h (normal f p) - normal f (spatial i h p) =
    Complex.I • normal (ρ w i h f) p

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance targetReal : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def SymmetricOn (W : Submodule ℂ V) (J : V →ₗ[ℂ] E) (T : Module.End ℂ V) : Prop :=
  ∀ {p q : V}, p ∈ W → q ∈ W → ⟪J (T p),J q⟫_ℂ = ⟪J p,J (T q)⟫_ℂ

/-- Preservation of null states suffices for an operator to descend. -/
def Descends (W : Submodule ℂ V) (J : V →ₗ[ℂ] E) (T : Module.End ℂ V) : Prop :=
  ∀ {p : V}, p ∈ W → J p = 0 → J (T p) = 0

variable {W : Submodule ℂ V} {J : V →ₗ[ℂ] E} {T : Module.End ℂ V}

theorem SymmetricOn.descends (h : SymmetricOn W J T) (hs : ∀ {p}, p ∈ W → T p ∈ W) :
    Descends W J T := by
  intro p hp hn
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [h hp (hs hp),hn,inner_zero_left]

theorem Descends.congr (h : Descends W J T) {p q : V} (hp : p ∈ W) (hq : q ∈ W)
    (he : J p = J q) : J (T p) = J (T q) := by
  have hn := h (W.sub_mem hp hq) (by rw [map_sub,he,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at hn

namespace System
variable {w : ℝ} (A : System w V) (J : V →ₗ[ℂ] E) (p : V)

def transition : R →ₗ[ℝ] E where
  toFun f := J (A.normal f p)
  map_add' f g := by rw [A.add,map_add]
  map_smul' c f := by rw [A.scale,map_smul]; rfl

theorem transition_apply (f : R) : A.transition J p f = J (A.normal f p) := rfl

def PairSymmetry : Prop :=
  ∀ i h f g, ⟪J (A.spatial i h (A.normal f p)),J (A.normal g p)⟫_ℂ =
    ⟪J (A.normal f p),J (A.spatial i h (A.normal g p))⟫_ℂ

theorem response (hn : ∀ i h f, J (A.normal f (A.spatial i h p)) = 0)
    (i : Fin 3) (h f : R) :
    J (A.spatial i h (A.normal f p)) = Complex.I • J (A.normal (ρ w i h f) p) := by
  have e := congrArg J (A.bracket i h f p)
  rwa [map_sub,hn,sub_zero,map_smul] at e

/-- Only the term moving the initial state has to vanish modulo J. -/
theorem covariant (hn : ∀ i h f, J (A.normal f (A.spatial i h p)) = 0)
    (hs : A.PairSymmetry J p) : ComplexInvariant w (A.transition J p) := by
  intro i h f g
  have e := hs i h f g
  rw [A.response J p hn,A.response J p hn,inner_smul_left,inner_smul_right,
    Complex.conj_I,neg_mul,neg_eq_iff_add_eq_zero,← mul_add] at e
  exact (mul_eq_zero.mp e).resolve_left Complex.I_ne_zero

theorem exact_covariant (hp : ∀ i h, A.spatial i h p = 0)
    (hs : A.PairSymmetry J p) : ComplexInvariant w (A.transition J p) :=
  A.covariant J p (by intro i h f; rw [hp,map_zero,map_zero]) hs

/-- An invariant domain. Normal symmetry is deliberately absent. -/
structure Core (A : System w V) (W : Submodule ℂ V) (J : V →ₗ[ℂ] E) : Prop where
  normal : ∀ f {q}, q ∈ W → A.normal f q ∈ W
  spatial : ∀ i h {q}, q ∈ W → A.spatial i h q ∈ W
  symmetric : ∀ i h, SymmetricOn W J (A.spatial i h)

variable {A J p}

theorem Core.pairs (h : A.Core W J) (hp : p ∈ W) : A.PairSymmetry J p :=
  fun i x f g => h.symmetric i x (h.normal f hp) (h.normal g hp)

theorem Core.exact (h : A.Core W J) (hp : p ∈ W) (hs : ∀ i x, A.spatial i x p = 0) :
    ComplexInvariant w (A.transition J p) :=
  A.exact_covariant J p hs (h.pairs hp)

theorem Core.quotient (h : A.Core W J) (hn : ∀ f, Descends W J (A.normal f))
    (hp : p ∈ W) (hs : ∀ i x, J (A.spatial i x p) = 0) :
    ComplexInvariant w (A.transition J p) :=
  A.covariant J p (fun i x f => hn f (h.spatial i x hp) (hs i x)) (h.pairs hp)

theorem Core.quotient_of_symmetric (h : A.Core W J)
    (hn : ∀ f, SymmetricOn W J (A.normal f)) (hp : p ∈ W)
    (hs : ∀ i x, J (A.spatial i x p) = 0) : ComplexInvariant w (A.transition J p) :=
  h.quotient (fun f => SymmetricOn.descends (hn f) (h.normal f)) hp hs

#print axioms covariant
#print axioms exact_covariant
#print axioms Core.quotient
#print axioms Core.quotient_of_symmetric

end System
end ADM.Quantum.DensityCov
