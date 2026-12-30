import TorusSharpScore
import TorusSharpNumber

/-! # The sum of the five occupation means bounds each centered error -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

def NumberFinite (ψ : ℝ → ↥neutral) :=
  ∀ h > 0, ∀ i, Summable (countWeight i (ψ h))

def shearEnergy (h : ℝ) (x : ↥neutral) : ℝ :=
  ∑ i : Fin 5, h * ∑' μ, countWeight i x μ

def targetEnergy (α : Labels) : ℝ := ∑ i : Fin 5, ‖α (mode i)‖^2

/-- The dimensionless sum of the five occupation numbers, times h.
It is neither the nonlinear Hamiltonian nor a wave-frequency budget. -/
def NoExcess (α : Labels) (ψ : ℝ → ↥neutral) :=
  NumberFinite ψ ∧
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), shearEnergy h (ψ h) < targetEnergy α + δ

theorem score_sum (hp : Localized α ψ) :
    Tendsto (fun h => ∑ i : Fin 5, husimi (ψ h) h (score i (α (mode i)))) (𝓝[>] 0)
      (𝓝 (targetEnergy α)) :=
  tendsto_finset_sum _ (fun i _ => score_limit hp i)

theorem excess_bound {x : ↥neutral} (hh : 0 < h) (hx : ‖x‖ = 1)
    (hn : ∀ i, Summable (countWeight i x)) (α : Labels) (i : Fin 5) :
    moment i h (α (mode i)) x + 2 * (∑ j : Fin 5, husimi x h (score j (α (mode j)))) ≤
      2 * (shearEnergy h x + 5*h) := by
  have hs (k : Fin 5) : Valid k h x := by
    obtain ⟨q,p,hq,hp⟩ := graph_of_count hh (hn k)
    exact fun z => (Husimi.integrated hh.ne' hq hp z).1
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => moment_bound (hs j) (α (mode j)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
  have e : ∑ j : Fin 5, moment j h 0 x = shearEnergy h x + 5*h := by
    simp only [moment,fun j => (husimi_count hh hx (hn j)).2,mul_add,mul_one,
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
      Nat.cast_ofNat,shearEnergy]
  rw [e] at he
  exact (add_le_add_right (Finset.single_le_sum (f:=fun j => moment j h (α (mode j)) x)
    (fun _ _ => moment_nonneg _ _ _ _) (Finset.mem_univ i)) _).trans he

#print axioms score_sum
#print axioms excess_bound

end ADM.Quantum.Sharp.Free
