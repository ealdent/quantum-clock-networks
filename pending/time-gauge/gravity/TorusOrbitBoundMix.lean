import TorusOrbitBoundPair

/-! # The transport derivative of a smooth minimum is a convex combination -/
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

def column (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (R : Finset Site) (t : ℝ) (z : Labels) : Mode R → ℂ :=
  ∑ i : Mode R,
     ((quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (embed R i) Complex.I z /
         Real.sqrt 2) • axis i 1 -
      (quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (embed R i) 1 z /
         Real.sqrt 2) • axis i Complex.I)

theorem rate_column (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (f : (Mode R → ℂ) → ℝ) :
    cylinderRate β ρ w t z f = fderiv ℝ f (z ∘ embed R) (column β ρ w R t z) := by
  rw [column,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem axis_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h : Differentiable ℝ f) (x y : E) :
    HasDerivAt (fun s : ℝ => f (x+s • y)) (fderiv ℝ f x y) 0 := by
  have he : HasDerivAt (fun s : ℝ => x+s • y) y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have hf : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • y) := by
    rw [zero_smul,add_zero]
    exact (h x).hasFDerivAt
  exact hf.comp_hasDerivAt (0:ℝ) he

theorem Trial.smaller_deriv (hd : 0 < δ) (P Q : Trial T R) (ht : |t| ≤ T)
    (x y : Mode R → ℂ) :
    fderiv ℝ ((smaller hd P Q).val t).value x y =
      share δ ((P.val t).value x) ((Q.val t).value x) * fderiv ℝ (P.val t).value x y +
      (1-share δ ((P.val t).value x) ((Q.val t).value x)) * fderiv ℝ (Q.val t).value x y := by
  have h (B : Trial T R) := axis_deriv ((B.jet t ht).contDiff.differentiable (by norm_num)) x y
  have he := soft_deriv hd (h P) (h Q)
  simp only [zero_smul,add_zero] at he
  exact (h (smaller hd P Q)).unique he

theorem Trial.smaller_total (hd : 0 < δ) (P Q : Trial T R)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (ht : |t| ≤ T) (z : Labels) :
    (smaller hd P Q).total β ρ w ht z =
      share δ (P.sample t z) (Q.sample t z) * P.total β ρ w ht z +
      (1-share δ (P.sample t z) (Q.sample t z)) * Q.total β ρ w ht z := by
  simp only [total,rate_column,smaller_deriv hd P Q ht]
  simp only [smaller,Probe.blend,sample]
  ring

#print axioms Trial.smaller_total
end ADM.Quantum.Osgood
