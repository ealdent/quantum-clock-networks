import Formal.ClockBlindCostPhysical

/-!
A finite family of unannounced spacings can force the full extra cost on a fixed ordered population list. The steps can be confined to an arbitrarily small positive interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}
variable {d : I → Fin 3} {U V : I → Lab} {B : Finset I}
variable {R : Mat (I → Lab)} {M : Operator (I → Lab)}
open BlindStep (Reads Physical)
open PortCut (Ordered changes candidates)
open LagMoment (Scheme Keys gap)
variable {S T : Set ℝ}

variable {x₀ : ℝ} {xs : List ℝ}

theorem even (u : Terms n f) : Terms ((n/2)*2) f := by
  induction u with
  | one c l h b => exact .one c l h (by omega)
  | add _ _ x y => exact x.add y

theorem test (o : Ordered (x₀::xs)) (e : candidates (x₀::xs) ⊆ S)
    (r : Reads S T n) (A : Scheme (candidates (x₀::xs)) m) (h : ((n-3)/2)*2 ≤ m)
    (b : t ∈ Set.Ioo (0:ℝ) π) {δ : ℝ} (q : 0 < δ) (u : δ ≤ PortRead.gain t)
    (a : ∀ j, gap A δ j ∈ T) : 4 * changes x₀ xs ≤ n-3 := by
  obtain ⟨l,v,M,_,g⟩ := r
  obtain ⟨f,k,j⟩ := physical M l.label
  have c : Fintype.card l.Ports - 3 ≤ n-3 := Nat.sub_le_sub_right v 3
  suffices w : 4 * changes x₀ xs ≤ ((n-3)/2)*2 by omega
  apply LagMoment.test A o (even (k.raise c)) h δ
  intro p y i
  obtain ⟨z,w⟩ := LagMoment.at_step A b q u i
  rw [← w]
  exact j p (PortCut.inside (o.1 p y)) _ ⟨z.1,z.2.trans_lt b.2⟩ (g p (e y) _ (a i))

theorem three (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (r : Reads S T n) (v : t ∈ T) : 3 ≤ n :=
  PortRead.minimum e (PortRead.lower s (BlindStep.fixed r v))

theorem exam (o : Ordered (x₀::xs)) (b : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    ∃ a : Keys (((n-3)/2)*2) → ℝ, (∀ j, a j ∈ Set.Ioc (0:ℝ) t) ∧
      (Reads (candidates (x₀::xs)) (Set.range a) n → 4*changes x₀ xs+3 ≤ n) := by
  obtain ⟨A⟩ := LagMoment.create o (((n-3)/2)*2)
  have q := (PortRead.gains b).1
  refine ⟨gap A (PortRead.gain t),fun i => (LagMoment.at_step A b q le_rfl i).1,fun r => ?_⟩
  have u := test o (Set.Subset.refl _) r A le_rfl b q le_rfl (fun i => ⟨i,rfl⟩)
  have j := three (S:=candidates (x₀::xs)) (fun _ h => PortCut.inside (o.1 _ h))
    ⟨x₀,by simp [PortCut.candidates]⟩ r (Set.mem_range_self 0)
  omega

theorem lower (o : Ordered (x₀::xs)) (e : candidates (x₀::xs) ⊆ S)
    (r : Reads S T n) (b : t ∈ Set.Ioo (0:ℝ) π) (v : Set.Ioc (0:ℝ) t ⊆ T) :
    4*changes x₀ xs+3 ≤ n := by
  obtain ⟨a,u,j⟩ := exam o b n
  apply j
  obtain ⟨l,k,M,m,g⟩ := r
  refine ⟨l,k,M,m,fun p h y q => ?_⟩
  obtain ⟨i,rfl⟩ := q
  exact g p (e h) _ (v (u i))

end ClockNetwork.BlindCost
