import LatticeReducedForm

/-! # The scale Hamiltonian on the true vacuum solutions -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open HJ (rescale)
open HJ.Flow (hubble)
open EinsteinVertex (action)

def reducedEnergy (z : Q) (P : Tensor R) :=
  avg ((g z).w * kin (g z).q P P) - action z

theorem energy_at_zero (z : Q) (P : Tensor R) (hp : Sym P) :
    avg ((g z).energy (initial z 0 P hp) (minimal 0)) = reducedEnergy z P := by
  have h := initial_energy z 0 P hp
  norm_num only [zero_pow, mul_zero, zero_div, zero_smul, sub_zero] at h
  rw [h,map_sub,reducedEnergy,action,kin,sq]

theorem reducedEnergy_scale (s : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) :
    reducedEnergy (rescale (2*s) z) P = Real.exp s * reducedEnergy z P := by
  have h := scaled_energy s 0 z P hp
  norm_num only [mul_zero, zero_pow, zero_div] at h
  rw [← energy_at_zero _ P hp,← energy_at_zero z P hp,h,map_smul,smul_eq_mul]

theorem vacuum_identity {z : Q} {P : Tensor R} {c : ℝ} {w : State R}
    (hv : Vacuum c z w) (hm : w.P = c • (volumeCovector z 1).1 + P) (hp : Sym P) :
    (c/2) * avg (pair P (g z).q) = reducedEnergy z P := by
  have heq : w = initial z c P hp := by
    have ha := hv.vanish
    have hb := hv.rho
    have hd := hv.potential
    have he := hv.potential_deriv
    cases w
    simp only [initial,State.mk.injEq] at *
    exact ⟨hm,ha,hb,hd,he⟩
  have he := hv.energy
  rw [heq,initial_energy,sub_right_comm] at he
  have e := congrArg avg (sub_eq_zero.mp he)
  rw [map_sub,map_smul,smul_eq_mul,pair_comm (g z).q P] at e
  rw [sq] at e
  rw [reducedEnergy,action,kin,pair_comm (g z).q P]
  exact e.symm

variable {S : Finset Site} {x p : Data} {c s : ℝ} (u : Solution s c S x p)

theorem Solution.sym (t : ℝ) : Sym (u.P t) :=
  lifted_symm (sym_scale (metric_tt S p).sym (Real.exp (-(2*s))))
    (fun r => (u.regular.normal r).sym) t

theorem Solution.energy :
    ∀ᶠ t in 𝓝 (0:ℝ), u.H t = reducedEnergy (pencil s (metricField S x) t) (u.P t) := by
  filter_upwards [u.vacuum] with t ht
  rw [← vacuum_identity (P := u.P t) ht (u.momentum t) (u.sym t),Solution.H,Solution.scaleMomentum,hubble]
  change _ = c / 2 * avg (pair (u.P t) (u.q t))
  ring

theorem Solution.rescaled :
    ∀ᶠ t in 𝓝 (0:ℝ), u.H t =
      Real.exp s * reducedEnergy (path (metricField S x) t) (u.P t) := by
  filter_upwards [u.energy] with t ht
  rw [ht,pencil,reducedEnergy_scale _ _ _ (u.sym t)]

#print axioms vacuum_identity
#print axioms Solution.rescaled
end ADM.Quantum.LatticeReduced
