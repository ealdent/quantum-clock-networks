import SliceNeutralPointMark
import SlicePulseRate

/-! # One specified off-diagonal component suffices -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (R Point eval axis avg avg_apply avg_translate translate eval_translate)
open TorusAtlas (Atlas Ball weaken cutoff includeFinite project)
open TorusAtlas.Clip (Window Labels domain data data_mem time time_mem compact compactSet
  mem_compactSet compact_subset uniform_sections)
open LatticeChart (shifted shifted_scale shifted_add shifted_delta)
open AntiWick (Invariant turn)
open AntiWick.Infinite (neutral physical operator Space End)
open AntiWick.Infinite.Packet (circle orbit orbit_bound orbit_continuous orbit_invariant husimi husimi_orbit)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a : ℝ} {u : Atlas s c}

open Motion.Readout (meter)
open Sharp.Free (path)

/-- Normalization of a single 01 entry in the orthonormal shear basis. -/
def gain (s a t : ℝ) := a⁻¹ / Real.exp (2*time s a (s+t)) * Real.sqrt 2

theorem gain_pos (s t : ℝ) (ha : 0 < a) : 0 < gain s a t := by
  unfold gain
  positivity

private theorem matrix01 {V : Type} [AddCommGroup V] [Module ℂ V]
    (s a t : ℝ) (q : I → I → V) (hq : q 1 0 = q 0 1) :
    (∑ i, ∑ k, (weight s a t 2 i k : ℂ) • q i k) =
      (gain s a t : ℂ) • q 0 1 := by
  simp [Fin.sum_univ_three,weight,TorusModuli.matrix,hq]
  rw [← add_smul]
  apply congrArg (fun c : ℂ => c • q 0 1)
  unfold gain
  simp
  ring

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

theorem entry_eq (x : Point) :
    (gain s a t : ℂ) • pointOperator β ρ w h t x 0 1 = meter a ρ 2 h :=
  (matrix01 s a t (pointOperator β ρ w h t x) (symmetric β ρ w h t x 1 0)).symm.trans
    (shear_eq β ρ w h t x 2)

/-- The time argument is used both for the symbol's scale and for the unitary transport. -/
def evolved (x : Point) (i k : I) : End :=
  view (path β ρ w h) h (pointOperator β ρ w h t x i k) t

theorem evolved_entry_eq (x : Point) :
    (gain s a t : ℂ) • evolved β ρ w h t x 0 1 = Kick.future β ρ w 2 h t := by
  rw [Kick.future,← entry_eq β ρ w h t x]
  simp only [evolved,view,mul_smul_comm,smul_mul_assoc]

theorem evolved_shear_eq (x : Point) (j : Fin 5) :
    (∑ i, ∑ k, (weight s a t j i k : ℂ) • evolved β ρ w h t x i k) =
      Kick.future β ρ w j h t := by
  rw [Kick.future,← shear_eq β ρ w h t x j]
  simp only [evolved,view,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

#print axioms entry_eq
#print axioms evolved_entry_eq
#print axioms evolved_shear_eq
end ADM.Slice.NeutralPoint
