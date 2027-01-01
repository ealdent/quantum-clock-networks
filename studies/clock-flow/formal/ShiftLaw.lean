import ClockFlow.Parametric
import ClockFlow.LinearFilter
import ClockFlow.TwoTransitions

/-! Equivalence of a one-sided approximation test and translation
of the calibration. The ambient space and multiplicities may be arbitrary. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}
open Filter Topology
variable {K : Set ℂ}

variable {f : ℝ → ℝ} {s t : ℝ}

namespace Chart
variable (j : Chart K U X f s)
include j

theorem sees (g : Rate f) (h : Source U e) {z w : ℂ} (a : Pair f s z w) :
    Point U X e z w := by
  obtain ⟨u,rfl,rfl⟩ := (j.graph _ _).mpr a
  intro p q r v b
  let A : ℂ → C(K,ℂ) := ContinuousMap.const K
  let F := A p + A q*j.G + A r*coord K + A v*(j.G*coord K)
  have zero : j.p.act F e = 0 := by
    unfold F A
    simp only [j.p.add,j.p.mul,j.p.scalar,j.original,j.p.id]
    exact b
  have eq := h.separates j.p j.G j.original (j.injective g) j.unit F zero
  exact DFunLike.congr_fun eq u

theorem as_test [CompactSpace K] (g : Rate f) (h : Source U e) (a : Ahead U e (X e)) :
    Experiment U X e f s where
  one := h.unit
  quiet := h.quiet
  commute := j.commutes
  forward := a
  recover u v b d := by rw [← j.original]; exact j.p.recover _ _ _ b d
  pin := j.sees g h (Or.inl ⟨rfl,rfl⟩)
  spectrum x := j.sees g h (Or.inr ⟨x,rfl,rfl⟩)

theorem allows (a : Pass f s) : Ahead U e (X e) := by
  let c := frac (f s)
  let A : ℂ → C(K,ℂ) := ContinuousMap.const K
  have eq : coord K - A c*(j.G*coord K) = A c + A (1-2*c)*j.G := by
    ext u
    change (u:ℂ) - c*(j.G u*u) = c + (1-2*c)*j.G u
    rcases j.covers u with ⟨r,k⟩ | ⟨x,r,k⟩
    · rw [r,k]
      ring
    · rw [r,k,a x]
      exact expand (f s) (f x)
  have v := congrArg (fun q => j.p.act q e) eq
  unfold A at v
  simp only [j.p.sub,j.p.mul,j.p.add,j.p.scalar,j.original,j.p.id] at v
  exact forward_of_shift _ v

theorem one_transition [CompactSpace K] (g : Rate f) (h : Source U e) :
    Ahead U e (X e) ↔ Pass f s :=
  ⟨fun a => (j.as_test g h a).translate g,j.allows⟩

theorem two_transitions [CompactSpace K] {J : Set ℂ} [CompactSpace J]
    {Y : E ≃ₗᵢ[ℂ] E} (l : Chart J U Y f t) (g : Rate f) (h : Source U e)
    (q : Incommensurate s t) :
    Ahead U e (X e) ∧ Ahead U e (Y e) ↔ ∃ k : ℝ, 0 < k ∧ ∀ x, f x = x*k := by
  rw [j.one_transition g h,l.one_transition g h]
  constructor
  · exact fun a => scale g (both g q a.1 a.2)
  rintro ⟨k,_,a⟩
  constructor <;> intro x <;> rw [a,a x,a,add_mul]

end Chart
end ClockFlow.Calibration
