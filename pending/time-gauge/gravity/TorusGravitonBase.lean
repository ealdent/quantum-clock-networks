import TorusFluctODE
import TorusFluctEnergy

/-! # A pair of traveling gravitational waves at opposite momenta -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

def left (i : Site) : AllMode := .inr (i,true)
def right (i : Site) : AllMode := .inr (i,false)
def erase (i : Site) (z : Labels) : Labels :=
  Function.update (Function.update z (left i) 0) (right i) 0

def width (s : ℝ) (i : Site) := exp s * Real.sqrt (siteFreq i / 2)
def Matched (s : ℝ) (β : ScaleTT.Frame) : Prop := ∀ i, β.width i = width s i
def gain (s c : ℝ) (i : Site) := (-4/c) * exp (-s) * siteFreq i
def A (k t : ℝ) := k/2 * (exp t + exp (-3*t))
def B (k t : ℝ) := k/2 * (exp t - exp (-3*t))
def form (k t : ℝ) (z y : ℂ) :=
  A k t * (‖z‖^2 + ‖y‖^2) + B k t * (2 * (z*y).re)

def rhs (k t : ℝ) (X : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  Complex.I * ((A k t:ℂ) * ((2*(n:ℂ) - 2*(m:ℂ))*X n m) +
    (B k t:ℂ) * (((n:ℂ)+1)*X (n+1) m + (n:ℂ)*X (n-1) m -
      ((m:ℂ)+1)*X n (m+1) - (m:ℂ)*X n (m-1)))

def Residual (k T : ℝ) (R : Family) : Prop :=
  ∀ n m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ t : ℝ, |t| ≤ T → ∃ z : ℂ, HasDerivAt (R h n m) z t ∧
      ‖z - rhs k t (fun i j => R h i j t) n m‖ ≤ ε

structure Approx (k T : ℝ) (R : Family) : Prop where
  bound : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖R h n m t‖ ≤ 1
  initial : ∀ h : ℝ, 0 < h → ∀ n m : ℕ,
    R h n m 0 = if n = 0 ∧ m = 0 then 1 else 0
  residual : Residual k T R

def solution (v : ℝ → ℂ) (n m : ℕ) (t : ℝ) : ℂ :=
  ((1 - ‖v t‖^2 : ℝ) : ℂ) * conj (v t)^n * v t^m

structure Squeeze (k : ℝ) (v : ℝ → ℂ) : Prop where
  initial : v 0 = 0
  inside : ∀ t, ‖v t‖ < 1
  motion : ∀ t, HasDerivAt v
    (-Complex.I * (2*(A k t:ℂ)*v t + (B k t:ℂ)*(1+(v t)^2))) t

theorem distinct (i : Site) : left i ≠ right i := by simp [left,right]

theorem width_pos (s : ℝ) (i : Site) : 0 < width s i := by
  have h : 0 < siteFreq i := TensorForm.K_pos _
  unfold width
  positivity

def frame (s : ℝ) : ScaleTT.Frame := ⟨width s,width_pos s,1,zero_lt_one⟩

#print axioms distinct
#print axioms width_pos
#print axioms rhs
#print axioms Squeeze
#print axioms Approx

end ADM.Quantum.Osgood.Pair
