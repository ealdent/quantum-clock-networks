import ClockFlow.TailTotal
import ClockFlow.OrbitSide

/-! Assemble the discrete rational tests into a standard inclusion.
The two-sided word hypotheses and the spectral equations are explicit.
Construction of the translation group from this inclusion uses the
Wiesbrock–Araki–Zsidó theorem, external to the formalization. -/
noncomputable section
namespace ClockFlow.Rays
open Set
variable {A : Type*} [Monoid A] {S B M : Set A} {x y : A} {s t : ℝ}

open Laplace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [Zero V] {a : Flow A} {L : Bank E}
    {i : E → A} {T : ℝ → E → E} {P : Set E}

/-- The normal real matrix-entry functionals of [i(x),y] separate
commutation from noncommutation. -/
structure Experiment (a : Flow A) (L : Bank E) (i : E → A) (T : ℝ → E → E) (B : Set A) where
  act : ∀ t x, a.act t (i x) = i (T t x)
  detectors : A → Set (E →L[ℝ] ℝ)
  separate : ∀ y ∈ B, ∀ x, Commute (i x) y ↔ ∀ φ ∈ detectors y, φ x = 0
  orbit : ∀ y ∈ B, ∀ φ ∈ detectors y, Orbit L φ (fun x t => φ (T t x))

def Discrete (L : Bank E) (i : E → A) (P : Set E) (B : Set A) :=
  ∀ x ∈ P, ∀ y ∈ B, ∀ n : ℕ, Commute (i (L.U^[n] x)) y

theorem discrete_iff (k : Experiment a L i T B) :
    Discrete L i P B ↔ a.Test (i '' P) B := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩ y hy t ht
    rw [k.act,k.separate y hy]
    intro φ hφ
    exact (detector (x := x) (k.orbit y hy φ hφ)).mp
      (fun n => (k.separate y hy _).mp (h x hx y hy n) φ hφ) t ht
  intro h x hx y hy n
  rw [k.separate y hy]
  intro φ hφ
  apply (detector (x := x) (k.orbit y hy φ hφ)).mpr _ n
  intro t ht
  have g := h (i x) ⟨_,hx,rfl⟩ y hy t ht
  rw [k.act,k.separate y hy] at g
  exact g φ hφ

theorem inclusion (k : Experiment a L i T B) (read : V → A → ℂ)
    (m : alg M = M) (c : ¬ Flow.Total read (M ∩ M.centralizer))
    (s : a.all (i '' P) ⊆ M) (b : a.rev.all B ⊆ M)
    (p : a.Words read (i '' P)) (q : a.rev.Words read B)
    (h : Discrete L i P B) :
    a.Standard read M (a.ray (i '' P)) :=
  a.standard read m c s b p q ((discrete_iff k).mp h)

end ClockFlow.Rays
