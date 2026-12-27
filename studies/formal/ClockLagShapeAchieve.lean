import Formal.ClockLagShapeRealize

/-!
On compact population and ratio sets, strict signed positivity gives one constant that works for every scale. The construction succeeds separately on both signs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

structure Domain (S U : Set ℝ) : Prop where
  population : S ⊆ Set.Icc (0:ℝ) 1
  positive : U ⊆ Set.Ioc (0:ℝ) 1
  sources : S.Nonempty
  ratios : U.Nonempty
  closedS : IsCompact S
  closedU : IsCompact U

theorem floor (d : Domain S U) (h : Level n m f) (v : Separates S U f) :
    ∃ b > (0:ℝ), ∀ p ∈ S, ∀ u ∈ U, b ≤ u^2 * (skew p * f p u) := by
  let F := fun z : ℝ × ℝ => z.2^2 * (skew z.1 * f z.1 z.2)
  have a : Continuous F := by
    have c : Continuous (fun z : ℝ × ℝ => skew z.1) := by
      unfold PortPoly.skew PortPoly.overlap
      fun_prop
    exact (continuous_snd.pow 2).mul (c.mul h.regular)
  obtain ⟨⟨p,u⟩,⟨j,k⟩,y⟩ := (d.closedS.prod d.closedU).exists_isMinOn
    (d.sources.prod d.ratios) a.continuousOn
  exact ⟨_,mul_pos (sq_pos_of_pos (d.positive k).1) (v p j u k),
    fun x g z s => y (show (x,z) ∈ S ×ˢ U from ⟨g,s⟩)⟩

theorem estimate (s : Short t) (h : u ∈ Set.Ioc (0:ℝ) 1) (g : 0 < skew p * f p u)
    (j : b ≤ u^2 * (skew p * f p u)) (c : 0 < b) (m : ℕ) :
    LagPower.floorRate m * b * t^(2*m+3) ≤ signal m f t p u := by
  calc
    _ = LagPower.floorRate m * t^(2*m+3) * b := by ring
    _ ≤ LagPower.amplitude m t * (u^2 * (skew p * f p u)) :=
      mul_le_mul (LagPower.achieved s m) j c.le
        (mul_nonneg (PortRead.gains s.openStep).2.le (pow_nonneg (LagPower.cosine s).1.1 _))
    _ = u^2 * PortRead.factor t * PortRead.gain t ^ m * (skew p * f p u) := by
      rw [LagPower.amplitude]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor s h) (pow_nonneg (LagPower.cosine s).1.1 _)) g.le

theorem achieve (d : Domain S U) (v : Test S U n m) :
    ∃ c > (0:ℝ), ∀ t, Short t → ∃ G : Game, G.cap n ∧ G.fits ∧
      ∀ z ∈ steps U t, Guarantee G S z (c*t^(2*m+3)) := by
  obtain ⟨f,w,q⟩ := v
  obtain ⟨b,y,r⟩ := floor d w q
  obtain ⟨a,e,j⟩ := realize w
  refine ⟨a*(LagPower.floorRate m*b),mul_pos e (mul_pos (LagPower.floor_pos m) y),
    fun t s => ?_⟩
  obtain ⟨G,g,z,k⟩ := j t s a (abs_of_pos e).le
  refine ⟨G,g,z,?_⟩
  rintro _ ⟨u,h,rfl⟩ p i x W o
  obtain ⟨c,l⟩ := k _ (d.population i) _ (d.positive h) x W o
  have b := mul_le_mul_of_nonneg_left (estimate s (d.positive h) (q _ i _ h) (r _ i _ h) y m) e.le
  rw [l,c,mul_assoc a]
  exact ⟨sub_le_sub_left b _,add_le_add_left b _⟩

end ClockNetwork.LagShape
