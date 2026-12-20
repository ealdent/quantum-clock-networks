import Formal.ClockSeparableClockTickets

/-!
A second classical choice balances the diagonal marginals.
The response is constant over this second ticket whenever
its diagonal mass and complex contrasts are constant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

def Balanced (w : I → ℝ) (a : I → Site → ℂ) : Prop :=
  ∀ i, (∑ k, w k * Complex.normSq (a k i)) = 1/4

theorem margin (h : weight a = 1) (g : weight b = 1) (i : Site) :
    (∑ j, twirl a b (i,j) (i,j)) = ↑(Complex.normSq (a i)) ∧
    (∑ j, twirl a b (j,i) (j,i)) = ↑(Complex.normSq (b i)) := by
  unfold weight at h g
  simp only [diagonal,← mul_sum,← sum_mul,← Complex.ofReal_sum,h,g,
    Complex.ofReal_one,one_mul,mul_one,and_self]

theorem flat_blend {A B : I → Site → ℂ} (a : ∀ k, weight (A k) = 1)
    (b : ∀ k, weight (B k) = 1) (g : Balanced w A) (e : Balanced w B) :
    Flat (blend w (fun k => twirl (A k) (B k))) := by
  intro i
  simp only [blend,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  constructor
  · rw [sum_comm]
    simp only [← mul_sum,fun k => (margin (a k) (b k) i).1,← Complex.ofReal_mul,
      ← Complex.ofReal_sum,g i,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [sum_comm]
  simp only [← mul_sum,fun k => (margin (a k) (b k) i).2,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,e i,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

def Build (r m : ℝ) (z : Bool → ℂ) :=
  ∃ ρ, Separable ρ ∧ Masked ρ ∧ Flat ρ ∧ Fits r ρ m z

theorem prepare (r : ℝ) {A B : I → Site → ℂ} (p : Law w)
    (a : ∀ k, weight (A k) = 1) (b : ∀ k, weight (B k) = 1)
    (g : Balanced w A) (e : Balanced w B)
    (c : ∀ k, weight (A k * B k) = m)
    (f : ∀ k, amplitude (A k * B k) = z) : Build r m z := by
  refine ⟨blend w (fun k => twirl (A k) (B k)),
    blend_products p fun k => product_state (a k) (b k),
    blend_masked w fun _ => masked _ _,flat_blend a b g e,?_⟩
  intro j s
  rw [expected]
  simp only [fun i => sound r (A i) (B i) j s,c,f,← sum_mul,p.2,one_mul]

end ClockNetwork.SeparableClock
