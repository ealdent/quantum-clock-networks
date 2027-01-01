import GowdyFockContinuity

/-! # Exact, strongly continuous evolution of an infinite real tower

A phase convention at one reference area is sufficient. Two procedures
for fixing the phase give identical physics on the Weyl observables.
The paired modes and the residual translation constraint are separate. -/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product UV
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

def origin : Time := ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

def evolution : Time → Time → Op Sector := between (transport origin)

theorem identity (s : Time) (x : Sector) : evolution s s x = x :=
  between_self (transport origin) s x

theorem composition (s t u : Time) (x : Sector) :
    evolution t u (evolution s t x) = evolution s u x :=
  between_comp (transport origin) s t u x

theorem continuity :
    Continuous (fun z : Time × Time × Sector => evolution z.1 z.2.1 z.2.2) :=
  between_joint (transport origin) (transport_continuous origin)

theorem plane_eq (s t : Time) : (fun i => Weyl.evolve (freq_pos i) s t) =
    (fun i => between (fun u => one origin u i) s t) := by funext i; rfl

theorem implements (s t : Time) :
    Product.Implements Position.h (fun i => Weyl.evolve (freq_pos i) s t) (evolution s t) := by
  rw [plane_eq, evolution]
  exact between_local (h := Position.h) (U := one origin) (A := transport origin)
    (fun u => implement_implements Position.h (one origin u) (one_allowed origin u)) s t

theorem covariant (s t : Time) : Covariant (transfer s t) (evolution s t) := by
  intro i q p x
  exact implements s t i (W q p) _ (evolve_covariance (freq_pos i) s t q p) x

theorem unique (s t : Time) {R : Op Sector} (hr : Covariant (transfer s t) R) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, R x = c • evolution s t x := phase hr (covariant s t)

theorem evolution_phase (s t : Time) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, evolution s t x = c • transport s t x :=
  phase (covariant s t) (transport_covariant s t)

#print axioms identity
#print axioms composition
#print axioms continuity
#print axioms implements
#print axioms covariant
#print axioms unique
#print axioms evolution_phase
end ADM.Gowdy.Fock
