import TorusStripeData

/-! # TT projection and the explicit scalar and longitudinal correction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Helix (constField eval_constField)
open TorusLapse (flatGauge cut_flat)
open LatticeGauge (strain strain_entry)
open LatticeChart (Complement)
open LatticeLift (sym_scale)

def axial (r : ℝ) (p : ℝ) : Vec R := ![r • offset p,0,0]

theorem axial_mean (r p : ℝ) (i : I) : avg (axial r p i) = 0 := by
  fin_cases i <;> simp [axial,map_smul,offset_mean]

theorem axial_strain (r p : ℝ) :
    strain (axial r p) = block ((2*r:ℝ) • (wave p ^2 - constField (mass p))) 0 0 := by
  funext i j
  rw [strain_entry]
  have d₁ := offset_transverse p (show (1:I) ≠ 0 by decide)
  have d₂ := offset_transverse p (show (2:I) ≠ 0 by decide)
  fin_cases i <;> fin_cases j <;>
    simp [axial,block,Derivation.map_smul,d₁,d₂,offset_d,two_mul,add_smul]

def bare (p : ℝ) : Tensor R :=
  block 0 (wave p - (1/2:ℝ) • (wave p ^2)) (-wave p - (1/2:ℝ) • (wave p ^2))

def trial (s H p : ℝ) := (H * Real.exp s) • bare p

theorem bare_sym (p : ℝ) : Sym (bare p) := block_sym _ _ _
theorem trial_sym (s H p : ℝ) : Sym (trial s H p) := sym_scale (bare_sym p) _

def traceTerm (p : ℝ) := constField (mass p / 6) - (1/2:ℝ) • (wave p ^2)

theorem split_bare (p : ℝ) :
    bare p - frame (seed p) = flatGauge (traceTerm p) (axial (1/4) p) := by
  rw [flatGauge,axial_strain,seed,map_add,map_smul,map_smul,frame_mode,frame_axis]
  funext i j
  apply eval_ext; intro x
  fin_cases i <;> fin_cases j <;>
    simp [bare,block,traceTerm,delta,map_smul,map_ofNat] <;> ring

def correction (s H p : ℝ) : Tensor R :=
  (H * Real.exp s) • flatGauge (traceTerm p) (axial (1/4) p)

theorem correction_eq (hd : Ball s u.t (data s H p)) :
    trial s H p - Real.exp (-(2*s)) • u.K (data s H p) = correction s H p := by
  rw [raw hd,trial,correction,← split_bare,smul_sub]

theorem correction_cut (s H p : ℝ) : Complement (correction s H p) := by
  refine ⟨?_,?_⟩
  · rw [correction,← split_bare]
    refine sym_scale ?_ _
    intro i j
    simp only [Pi.sub_apply,bare_sym p i j,(frame_free (seed p)).sym i j]
  intro A ha ht hd
  rw [correction,LatticeLift.pair_rate,map_smul,pair_comm,
    cut_flat (show LatticeAtlas.Free A from ⟨ha,ht,hd⟩),smul_zero]

#print axioms split_bare
#print axioms correction_cut

end ADM.Quantum.TorusAtlas.Stripe
