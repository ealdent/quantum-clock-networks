import SliceWeylSmear
import SliceWeylProjector

/-! # Polynomial Fourier kernels for spatially smeared tidal fields. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000

def wave (k : Momentum) : Vec ℝ := fun j => (k j:ℝ)

def area (p : Profile δ) (k : Momentum) : ℝ := ∏ i, p.a (k i)

def hit (a i : I) : ℕ := if i = a then 1 else 0

def powers (p : Profile δ) (d : I → ℕ) (k : Momentum) : ℂ :=
  ∏ i, (k i : ℂ)^(d i) * (p.a (k i):ℂ)

theorem mono (k : Momentum) (a : I) :
    ∏ i, (k i : ℂ) ^ hit a i = (wave k a:ℂ) := by
  simp [hit,wave,pow_ite]

theorem power_formula (p : Profile δ) (d : I → ℕ) (k : Momentum) :
    powers p d k = (∏ i, (k i:ℂ)^d i) * (area p k:ℂ) := by
  simp only [powers,Finset.prod_mul_distrib,area,Complex.ofReal_prod]
def Vanish (p : Profile δ) (F : Momentum → ℂ) : Prop :=
  ∀ d : I → ℕ, (∀ i, d i ≤ 4) → HasSum (fun k => powers p d k * F k) 0

def Fits (p : Profile δ) (f : Momentum → ℝ) : Prop :=
  ∀ F, Vanish p F → HasSum (fun k => ((f k * area p k:ℝ):ℂ) * F k) 0

theorem Fits.sum {ι : Type} [Fintype ι] {f : ι → Momentum → ℝ}
    (h : ∀ i, Fits p (f i)) : Fits p (fun k => ∑ i, f i k) := by
  intro F hF
  simpa only [Finset.sum_mul,Complex.ofReal_sum,Finset.sum_const_zero] using
    hasSum_sum (s:=Finset.univ) (fun i _ => h i F hF)

theorem hit_le (i j : I) : hit i j ≤ 1 := by unfold hit; split <;> simp

theorem Fits.monomial3 (p : Profile δ) (v : ℝ) (a b c : I) :
    Fits p (fun k => v * wave k a * wave k b * wave k c) := by
  intro F hF
  let d : I → ℕ := fun i => hit a i + hit b i + hit c i
  have h (i : I) : d i ≤ 4 := by
    dsimp [d]
    have := hit_le a i
    have := hit_le b i
    have := hit_le c i
    omega
  have hh := (hF d h).mul_left (v:ℂ)
  rw [mul_zero] at hh
  refine hh.congr_fun ?_
  intro k
  simp only [d,power_formula,pow_add,Finset.prod_mul_distrib,mono,Complex.ofReal_mul]
  ring

theorem Fits.monomial4 (p : Profile δ) (v : ℝ) (a b c e : I) :
    Fits p (fun k => v * wave k a * wave k b * wave k c * wave k e) := by
  intro F hF
  let d : I → ℕ := fun i => hit a i + hit b i + hit c i + hit e i
  have h (i : I) : d i ≤ 4 := by
    dsimp [d]
    have := hit_le a i
    have := hit_le b i
    have := hit_le c i
    have := hit_le e i
    omega
  have hh := (hF d h).mul_left (v:ℂ)
  rw [mul_zero] at hh
  refine hh.congr_fun ?_
  intro k
  simp only [d,power_formula,pow_add,Finset.prod_mul_distrib,mono,Complex.ofReal_mul]
  ring

#print axioms mono
#print axioms power_formula
#print axioms Fits.sum
#print axioms hit_le
#print axioms Fits.monomial3
#print axioms Fits.monomial4

end Tidal

end ADM.Slice
