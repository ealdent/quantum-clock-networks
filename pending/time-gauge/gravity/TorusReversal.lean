import TorusReversalFlow
import TorusGravitonEdgeTravel

/-! # An exact ambiguity of the sign for momentum-even detectors -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate rawQ)
open Osgood (clockU atPlanck)
open Osgood.Pair.Sample (Hilbert ev ev_eq)
open Osgood.Pair.Edge (travel)
open TorusUnitary (Path)

variable {s c a : ℝ} {u : Atlas s c} {v : Atlas s (-c)}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hu : Window u a) (hv : Window v a)

/-- The same fixed canonical frame and radius are used on both branches.
Matching is not required at any frequency. -/
theorem travel_reverse (h x : ℝ) (y : Hilbert) (t : ℝ) :
    travel β ρ hv h x (J y) t = J (travel β ρ hu h x y t) := by
  simp only [travel,clockU,Path.evolve_symm,evolve_reverse (atPlanck β h) ρ hu hv]

theorem travel_reverse_born (h x : ℝ) (y : Hilbert) (t : ℝ) (F : End) :
    ev (travel β ρ hv h x (J y) t) F = ev (travel β ρ hu h x y t) (mirror F) := by
  rw [travel_reverse β ρ hu hv,ev_mirror]

theorem vacuum_born (h x t : ℝ) (F : End) :
    ev (travel β ρ hv h x vacuum t) F = ev (travel β ρ hu h x vacuum t) (mirror F) := by
  simpa only [J_vacuum] using travel_reverse_born β ρ hu hv h x vacuum t F

theorem vacuum_even (h x t : ℝ) {F : End} (he : mirror F = F) :
    ev (travel β ρ hv h x vacuum t) F = ev (travel β ρ hu h x vacuum t) F := by
  rw [vacuum_born β ρ hu hv,he]

theorem vacuum_contrast (h x t : ℝ) (F : End) :
    |ev (travel β ρ hu h x vacuum t) F - ev (travel β ρ hv h x vacuum t) F| ≤
      ‖F - mirror F‖ := by
  rw [vacuum_born β ρ hu hv,← map_sub,ev_eq]
  let y := travel β ρ hu h x vacuum t
  have hy : ‖y‖ = 1 := Osgood.Pair.Edge.travel_unit β ρ hu h x t vacuum_unit
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm y _).trans ?_)
  rw [hy,one_mul]
  simpa only [hy,mul_one] using (F - mirror F).le_opNorm y

#print axioms travel_reverse
#print axioms travel_reverse_born
#print axioms vacuum_even
#print axioms vacuum_contrast
end ADM.Quantum.Reversal
