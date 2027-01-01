import InvariantDifference
import InvariantControl

/-! # First-order changes of scalar phases cost at most one frequency

The first commutator of a normal with a phase multiplier differentiates
that phase exactly once, even for curvature-dependent labels. The Euler
derivative is taken on the fixed argument before integrating by parts.
-/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 220000

def Regular (P : ℕ → Interaction) :=
  boundedBy (fun _ => 1) (fun n => (P n).val) (InvariantPhase.f^2) ∧
  boundedBy eps (fun n => (P n).slope) (4*scalar^2+1)

theorem cosine_regular : Regular cosine := ⟨phase_bounds.1,derivative_bounds.1⟩
theorem sine_regular : Regular sine := ⟨phase_bounds.2,derivative_bounds.2⟩

variable {P : ℕ → Interaction}

theorem Regular.value (h : Regular P) (a : L) :
    Majorized (fun n z => (region.calculus.value z (a * (P n).val):ℂ)) := by
  simpa only [Complex.ofReal_one,one_mul] using h.1.integrated a

theorem along_phase (w : J → L) (a : L) (b : Interaction) :
    region.along w (a*b.val) = region.along w a * b.val +
      (a * region.along w scalar) * b.slope := by
  apply region.extForm
  intro z
  simp only [map_add,map_mul,Region.read_along,Region.velocity_mul,b.field]
  ring

theorem Regular.along (h : Regular P) (w : J → L) (a : L) :
    Majorized (fun n z => (eps n:ℂ) *
      (region.calculus.value z (region.along w (a*(P n).val)):ℂ)) := by
  simp only [along_phase,HJ.value_add,Complex.ofReal_add,mul_add]
  exact (eps_bound.mul (h.value _)).add (h.2.integrated _)

theorem gamma_value (N : R) (a b : L) (z : Q) :
    region.calculus.value z (γ N a b) =
      region.calculus.value z (region.along ((kernel N).act (region.momenta b)) a) := by
  rw [γ,((normal (Interaction.const 0) 0 N).sym z).on_atom]
  change pairing (region.mom z a) ((kernel N).A z (region.mom z b)) =
    avg (region.read z (region.along _ _))
  rw [← region.euler,Region.read_along,(kernel N).read]
  rfl

theorem Regular.gamma (h : Regular P) (N : R) (a : L) (p : Poly L) :
    Majorized (fun k z => (eps k:ℂ) *
      (Poly.ev (region.calculus.value z) (Poly.gamma (γ N) (.atom (a*(P k).val)) p):ℂ)) := by
  induction p with
  | lit r =>
    simp only [Poly.ev_gamma_lit_right,Complex.ofReal_zero,mul_zero]
    exact Majorized.const _
  | atom b =>
    change Majorized (fun k z => (eps k:ℂ) *
      (region.calculus.value z (γ N (a*(P k).val) b):ℂ))
    simp only [gamma_value]
    exact h.along _ _
  | add p q hp hq =>
    simp only [Poly.ev_gamma_add_right,Complex.ofReal_add,mul_add]
    exact hp.add hq
  | mul p q hp hq =>
    simp only [Poly.ev_gamma_mul_right,Complex.ofReal_add,Complex.ofReal_mul]
    convert (hp.mul (Majorized.fixedReal q)).add ((Majorized.fixedReal p).mul hq) using 1
    funext k z
    ring

theorem Regular.commutator (h : Regular P) (N : R) (a : L) (p : Wave) :
    Majorized (fun k z => (eps k:ℂ) *
      (br (gravK N) (mult (a*(P k).val)) p).val z) := by
  obtain ⟨p,q,rfl⟩ := Domain.cases _ p
  simp only [gravK_mul_wave,Domain.amp]
  convert (Majorized.const (-2)).mul
    ((h.gamma N a p).add ((Majorized.const Complex.I).mul (h.gamma N a q))) using 1
  funext k z
  ring

#print axioms cosine_regular
#print axioms sine_regular
#print axioms Regular.along
#print axioms Regular.gamma
#print axioms Regular.commutator
end ADM.Quantum.Invariant
