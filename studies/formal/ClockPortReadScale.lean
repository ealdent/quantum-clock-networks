import Formal.ClockPortReadSignal

/-!
A classical random flip rescales a binary bias by any factor in the interval from −1 to 1. The new effect still conserves the same energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}

def mix (u : ℝ) (P Q : Operator Z) :=
  (u:ℂ) • P + ((1-u:ℝ):ℂ) • Q

def tune (u : ℝ) (P : Operator Z) := mix ((1+u)/2) P (1-P)

theorem mean_mix (u : ℝ) (P Q : Operator Z) (x : Z → ℂ) :
    mean (mix u P Q) x = u * mean P x + (1-u)*mean Q x := by
  simp only [mix,mean,LinearMap.add_apply,LinearMap.smul_apply,dot_scale_r,dot_add_r,
    Complex.re_ofReal_mul,Complex.add_re]

theorem valid {P Q : Operator Z} (g : u ∈ Set.Icc (0:ℝ) 1) (p : Effect P) (q : Effect Q) :
    Effect (mix u P Q) := by
  constructor
  · intro x y
    simp only [mix,LinearMap.smul_apply,LinearMap.add_apply,dot_scale_l,dot_scale_r,
      Complex.conj_ofReal,Universal.dot_plus,dot_add_r,p.herm x y,q.herm x y]
  · intro x
    rw [mean_mix]
    exact add_nonneg (mul_nonneg g.1 (p.lower x)) (mul_nonneg (sub_nonneg.mpr g.2) (q.lower x))
  intro x
  rw [mean_mix]
  linarith only [mul_le_mul_of_nonneg_left (p.upper x) g.1,
    mul_le_mul_of_nonneg_left (q.upper x) (sub_nonneg.mpr g.2)]

theorem commutes (c : Commute H (mat T)) (v : ℝ) : Commute H (mat (tune v T)) := by
  have a := OddMeter.negative c
  simp only [tune,mix,BinarySign.mat,map_add,map_smul]
  exact (c.smul_right _).add_right (a.smul_right _)

theorem fits (g : |u| ≤ 1) (m : Fits M) : Fits (tune u M) := by
  have r := abs_le.mp g
  exact ⟨valid ⟨by linarith,by linarith⟩ m.1 (Abstain.complement m.1),
    fun F => commutes (m.2 F) _⟩

theorem calibrated {ρ : Mat Z} (h : State ρ) (T : Operator Z) (u : ℝ) :
    probability (tune u T) ρ = 1/2 + u*(probability T ρ - 1/2) := by
  have b (w : ℝ) (P Q : Operator Z) :
      probability (mix w P Q) ρ = w*probability P ρ + (1-w)*probability Q ρ := by
    simp only [mix,probability,map_smul,map_add,Matrix.smul_mul,add_mul,
      Matrix.trace_smul,Matrix.trace_add,smul_eq_mul,Complex.re_ofReal_mul,Complex.add_re]
  rw [tune,b,Epoch.other h]
  ring

end ClockNetwork.PortRead
