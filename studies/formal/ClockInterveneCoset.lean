import Formal.ClockInterveneObserved
import Formal.ClockInterveneExactSize

/-! A translated copy of the m equally spaced phases in the outside spectrum suffices to simulate every m-periodic target, with the actual outside energies kept fixed. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
open Bridge
variable {O : Type} [Fintype A] [Fintype B] [Fintype Z] [Fintype O]
variable (P Q : A → ℝ) (R : Z → ℝ) (F : B → ℝ) (T : Detector (A × B) O)
variable {t : ℝ} {l : ℕ}

theorem stationary_with {ρ : Table A} {τ : Table B} (s : State ρ) (u : State τ)
    (v : conserving (sumLaw (P + Q) F) T)
    (c : ℝ) (f : ℝ → Z) (b : compatible (P + Q) (fun x => c - R x) f t ρ) :
    equipment P Q R t F T (Bridge.law P Q T ρ τ t (m := l)) := by
  obtain ⟨r,U,j,V,L,y,z,i,w,x⟩ := stationary_copy P Q F t s u _ _ b
  let K := link (P + Q) (fun x => c - R x) f
  refine ⟨_,U,_,j,K,0,r,V,fun o => L o + c,y,?_,i,?_,?_⟩
  · intro a d ne
    apply z
    intro eq
    simp only [combined,sumLaw,Pi.add_apply,Pi.zero_apply,K] at ne eq
    apply ne
    linarith
  · intro a d o h
    have q := w a d o h
    simp only [combined,sumLaw,Pi.add_apply,Pi.zero_apply,K] at q ⊢
    linarith
  intro q
  have g := (x l q).2
  rw [timing] at g
  funext o
  simp only [Bridge.law,Detector.output,Bridge.first,Pi.zero_apply,add_zero]
  exact congrArg Complex.re (g _ (v o))

omit [Fintype Z] in
theorem printed [NeZero m] (a : contains R t m) :
    ∃ (c : ℝ) (f : Fin m → Z), ∀ i : Fin m, Pulse.wave (t*(c - R (f i))) = Ladder.mode m i.val := by
  obtain ⟨v,p⟩ := a
  choose f g using p
  have u : tone R t (f 0) = v := by simpa [Ladder.mode,Pulse.wave] using g 0
  have b : v * conj v = 1 := by rw [← u]; exact Pulse.wave_unit _
  refine ⟨R (f 0),f,?_⟩
  intro i
  rw [show t * (R (f 0) - R (f i)) = -(t*R (f i)) - -(t*R (f 0)) by ring,← ratio]
  change tone R t (f i) * conj (tone R t (f 0)) = _
  rw [g i,u,mul_assoc,b,mul_one]

theorem enough_levels [NeZero m] {ρ : Table A} {τ : Table B}
    (s : State ρ) (u : State τ) (v : conserving (sumLaw (P + Q) F) T)
    (g : periodic (P + Q) t m ρ) (a : contains R t m) :
    equipment P Q R t F T (Bridge.law P Q T ρ τ t (m := l)) := by
  obtain ⟨c,o,h⟩ := printed R a
  let S (x : ℝ) (j : Fin m) := Ladder.mode m j.val = Pulse.wave (t*x)
  have d (x : ℝ) : ∃ i : Fin m, (∃ j : Fin m, S x j) → S x i := by
    by_cases e : ∃ j, S x j
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨0,fun k => (e k).elim⟩
  choose f e using d
  apply stationary_with P Q R F T s u v c (o ∘ f)
  intro i j r
  rw [Function.comp_apply,h]
  apply e
  obtain ⟨n,b⟩ := g i j r
  exact ⟨⟨n%m,Nat.mod_lt _ (NeZero.pos _)⟩,(Ladder.reduce n).trans b.symm⟩
end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
