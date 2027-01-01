import TorusOrbitBoundTurn

/-! # Translate a moving trial without changing its classical estimate -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


theorem column_turn (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (R : Finset Site) (t : ℝ) (z : Labels) (j : I) (l : ℝ) :
    rotate R j l (column β ρ w R t z) = column β ρ w R t (turn (direction j) l z) := by
  funext i
  have he : phase (direction j) l (embed R i) * conj (phase (direction j) l (embed R i)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
  rw [rotate_apply]
  suffices h : column β ρ w R t z i =
      conj (phase (direction j) l (embed R i)) * column β ρ w R t (turn (direction j) l z) i by
    rw [h,← mul_assoc,he,one_mul]
  rw [column_eval,column_eval,clock_axis_turn (unitFrame β) ρ w t z j l i Complex.I,
    clock_axis_turn (unitFrame β) ρ w t z j l i 1,mul_one]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.smul_re,
      Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,smul_eq_mul] <;>
    ring

def Probe.byMap {κ : Type} [Fintype κ] (A : Probe κ)
    (L : (κ → ℂ) →L[ℝ] (κ → ℂ)) : Probe κ where
  value z := A.value (L z)
  cap := A.cap
  bounded _ := A.bounded _
  measurable := A.measurable.comp L.continuous.measurable

def Trial.turnBy (P : Trial T R) (j : I) (l : ℝ) : Trial T R where
  val t := (P.val t).byMap (rotate R j l)
  rate t := (P.rate t).byMap (rotate R j l)
  cap := P.cap
  size t _ := P.size t _
  cost := P.cost * ‖rotate R j l‖ + P.cost * ‖rotate R j l‖ * ‖rotate R j l‖
  jet r hr := (P.jet r hr).comp (JetCap.clm (rotate R j l))
  slo t ht := by
    obtain ⟨M,hM⟩ := P.slo t ht
    exact ⟨M,hM.mono fun _ h x => h (rotate R j l x)⟩
  derivative r hr x := P.derivative _ hr (rotate R j l x)

theorem Trial.turnBy_total (P : Trial T R) (j : I) (l : ℝ)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : |t| ≤ T) (z : Labels) :
    (P.turnBy j l).total β ρ w ht z = P.total β ρ w ht (turn (direction j) l z) := by
  rw [total,total,rate_column,rate_column]
  change _ + fderiv ℝ ((P.val t).value ∘ (rotate R j l)) _ _ = _
  rw [fderiv_comp _ ((P.jet t ht).diff (mem_univ _)) (rotate R j l).differentiableAt,
    (rotate R j l).fderiv,ContinuousLinearMap.comp_apply,column_turn]
  rfl

#print axioms Trial.turnBy_total
end ADM.Quantum.Osgood
