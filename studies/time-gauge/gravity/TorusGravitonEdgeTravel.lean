import TorusGravitonEdgeEnergy
import TorusGravitonUniform
import TorusGravitonSampleEffects

/-! # Nonlinear residual with the same input at any launch scale -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

variable {S : Finset Site} {α : Site → ℂ}

/-- The vector is prepared at x. The inverse only expresses that vector in the
shared reference coordinates. Between the epochs there is one unitary evolution. -/
def travel (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h x : ℝ) (y : Hilbert) (t : ℝ) : Hilbert :=
  clockU (atPlanck β h) ρ w t ((clockU (atPlanck β h) ρ w x).symm y)

@[simp] theorem travel_self (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h x : ℝ) (y : Hilbert) : travel β ρ w h x y x = y :=
  LinearIsometryEquiv.apply_symm_apply _ y

@[simp] theorem travel_unit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h x t : ℝ) (hy : ‖y‖ = 1) : ‖travel β ρ w h x y t‖ = 1 := by
  rw [travel,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hy]

/-- The residual constant grows at most linearly with the launch cap.
No finite support restriction is imposed along the evolution. -/
theorem travel_control (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 →
      ∀ {S : Finset Site} {α : Site → ℂ} {N : ℕ} {y : Hilbert}, Prepared S α N y →
      ∀ x : ℝ, |x| ≤ a →
        Controlled s c a (C * ((N:ℝ)+1)) h (travel β ρ w h x y) := by
  obtain ⟨C,hC,hc⟩ := control_energy w ρ
  obtain ⟨D,hD,he⟩ := prepared_energy w ρ
  have hD0 := zero_le_one.trans hD
  refine ⟨C*(D+2),by positivity,?_⟩
  intro β hm h hh hs S α N y hy x hx
  let b := atPlanck β h
  have hq : b.hbar ^ ((9:ℝ)/10) = b.unit ^ ((9:ℝ)/5) := by
    rw [ScaleTT.Frame.hbar,← Real.rpow_natCast_mul b.positive.le]
    norm_num
  have hE := he b (at_matched hm h) hy x hx
  have hu : ‖(clockU b ρ w x).symm y‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,hy.unit]
  have hT := hc (D*((N:ℝ)+1)) (by positivity) _ hu β hm h hh hs
    (fun t ht => by rw [hq]; exact hE t ht)
  intro i L n m hn hm' t ht
  obtain ⟨z,hz,hb⟩ := hT i L n m hn hm' t ht
  refine ⟨z,hz,hb.trans ?_⟩
  have ha : C * (D * ((N:ℝ)+1)+2) ≤ C*(D+2)*((N:ℝ)+1) := by
    linarith only [mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) N)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)) (by positivity)

#print axioms travel_self
#print axioms travel_unit
#print axioms travel_control

end ADM.Quantum.Osgood.Pair.Edge
