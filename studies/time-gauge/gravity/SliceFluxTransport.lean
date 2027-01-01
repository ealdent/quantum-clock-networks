import SliceFluxSymbol

/-! # Tangential derivatives recover the normal frequency on a smooth graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
def left (G : Data) : Data →ₗ[R] R where
  toFun F := dot F G
  map_add' F H := by
    have ha (A B D : Tensor R) : pair (A+B) D = pair A D + pair B D := by
      rw [pair_comm,pair_add,pair_comm D A,pair_comm D B]
    simp only [dot,Prod.fst_add,Prod.snd_add,ha]
    abel
  map_smul' z F := dot_scale z F G

theorem dot_sym (F G : Data) : dot F G = dot G F := by
  rw [dot,pair_comm F.1,pair_comm F.2,dot]

theorem dot_times (F : Data) (A : Polarization) (f : R) :
    dot F (times A f) = f * dot F (times A 1) := by
  have he : times A f = f • times A 1 := by
    apply Prod.ext <;> funext i j <;> simp [times,field,smul_eq_mul]
  rw [he,dot_sym,dot_scale,dot_sym]

theorem S_shift (T : R) (w : ℝ) (p : Lattice) (r : ℝ) :
    S T w p r = C T w p (r-π/2) := by
  apply eval_ext
  intro x
  rw [S_eval,C_eval,arg,arg,← add_sub_assoc,Real.cos_sub_pi_div_two]

theorem gradient_wave (T : R) (m : Label) (r : ℝ) (F : Data) :
    ∑ i, dot (K i F) (grad i (datum T m r)) =
      (freq m.val.1) • density T F (datum T m (r-π/2)) := by
  have hs (G : Data) (A : Polarization) (w z : ℝ) (f g : R) :
      dot G (times A (z • f - w • (g * f))) =
        z • dot G (times A f) - w • (g * dot G (times A f)) := by
    rw [dot_times,dot_times G A f,sub_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc]
  simp only [datum,grad_times,d_C,hs,dot_K,Finset.sum_sub_distrib,
    ← Finset.smul_sum,along m.property,S_shift,density,smul_sub]

#print axioms dot_sym
#print axioms dot_times
#print axioms S_shift
#print axioms gradient_wave

end ADM.Slice.GraphFlux
