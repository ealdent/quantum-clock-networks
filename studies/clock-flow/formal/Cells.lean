import ClockFlow.NullAxes
import ClockFlow.TailTotal

/-! Local cells are relative commutants. The right-order separation
of their two tips implies locality; a null side already gives cyclicity. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

open Set
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
    {a b c d i j k l : ℝ}

def cell (M : ℝ → ℝ → Set A) (a b c d : ℝ) := M a b ∩ (M c d).centralizer

def Order (M : ℝ → ℝ → Set A) :=
  ∀ u v x y, M x y ⊆ M u v ↔ u ≤ x ∧ v ≤ y

namespace Order
variable (h : Order M)
include h

theorem smaller (p : i ≤ a) (q : j ≤ b) (r : c ≤ k) (s : d ≤ l) :
    cell M a b c d ⊆ cell M i j k l :=
  fun _ t => ⟨(h _ _ _ _).mpr ⟨p,q⟩ t.1,centralizer_subset ((h _ _ _ _).mpr ⟨r,s⟩) t.2⟩

theorem localize (p : c ≤ i) (q : d ≤ j) :
    cell M a b c d ⊆ (cell M i j k l).centralizer :=
  fun _ t => centralizer_subset (fun _ y => (h _ _ _ _).mpr ⟨p,q⟩ y.1) t.2

theorem cyclic {V : Type*} [Zero V] {read : V → A → ℂ} (q : b ≤ d)
    (edge : Rays.Flow.Total read (cell M a b c b)) :
    Rays.Flow.Total read (cell M a b c d) :=
  fun v p => edge v fun x t => p x (h.smaller le_rfl le_rfl le_rfl q t)

end Order

variable {G : Type*} [Group G] [MulAction G (Set A)] {X : Set A} {U V : ℝ → G}

omit [Monoid A] in
theorem cells (a : Axes X U V) (p : Flat U V) : Order (atPoint X U V) :=
  fun _ _ _ _ => a.order p

end ClockFlow.Wedge
