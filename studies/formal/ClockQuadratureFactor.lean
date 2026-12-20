import Formal.ClockQuadratureResult

/-!
Any pure component confined to a single row or a single
column of the bipartite amplitude matrix is a product.
Keep its weight explicit, including zero components.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

def Line (v : X × Y → ℂ) :=
  ∀ i j, v i ≠ 0 → v j ≠ 0 → i.1 = j.1 ∨ i.2 = j.2

omit [Fintype X] [Fintype Y] in
theorem product {v : X × Y → ℂ} (h : Line v) :
    ∃ a b, v = Apparatus.product a b := by
  by_cases g : ∀ i, v i = 0
  · exact ⟨0,0,by funext i;simp [Apparatus.product,g]⟩
  push Not at g
  obtain ⟨i,c⟩ := g
  by_cases a : ∀ k, v k ≠ 0 → k.1 = i.1
  · refine ⟨Meter.ket i.1,fun y => v (i.1,y),?_⟩
    funext k
    by_cases b : k.1 = i.1
    · rw [Apparatus.product,← b]
      simp [Meter.ket]
    have e : v k = 0 := Classical.byContradiction fun n => b (a k n)
    simp [e,Meter.ket,Apparatus.product,Ne.symm b]
  push Not at a
  obtain ⟨j,d,e⟩ := a
  have l := (h j i d c).resolve_left e
  refine ⟨fun x => v (x,i.2),Meter.ket i.2,?_⟩
  funext k
  by_cases b : k.2 = i.2
  · rw [Apparatus.product,← b]
    simp [Meter.ket]
  have f : v k = 0 := by
    by_contra m
    have p := (h k i m c).resolve_right b
    have u := (h k j m d).resolve_left (fun q => e (q.symm.trans p))
    exact b (u.trans l)
  simp [f,Meter.ket,Apparatus.product,Ne.symm b]

omit [Fintype Z] in
theorem scaled (v : Z → ℂ) (c : ℂ) : ray (c • v) = Complex.normSq c • ray v := by
  ext i j
  change c*v i * conj (c*v j) = Complex.normSq c • (v i * conj (v j))
  rw [map_mul,Complex.real_smul,← Complex.mul_conj]
  ring

theorem dirac (x : Z) : weight (Meter.ket x) = 1 := by
  simp [weight,Meter.ket,apply_ite Complex.normSq]

end ClockNetwork.Quadrature
