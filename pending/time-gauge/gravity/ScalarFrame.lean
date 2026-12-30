import ScalarFramePieces

/-! # The prescribed lapse and the fixed frame preserve finite scalar spectra -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

variable {u : Interaction} {κ b d : ℝ}

theorem five_half (h : Model u κ b d) (Λ : ℝ) :
    FiveOffsets (Half.halfH u Λ) := by
  have e : Half.halfH u Λ = fun r => source Λ r + mult (curve r) + core κ r +
      cubic b r + mult (gradTerm r) + remnant d r := by
    funext r
    have e := normal_eq h Λ r 0
    simpa only [scaled,conj,pre_flow.unit,mul_zero,neg_zero,one_mul,mul_one,ex_zero,
      one_smul] using e
  have e₀ : scalarOffset 0 := by unfold scalarOffset; omega
  have h₀ : FiveOffsets (source Λ) := FiveOffsets.single e₀ (shifts_source Λ)
  have hc : FiveOffsets (fun r => mult (curve r)) :=
    FiveOffsets.single e₀ fun r => ShiftsScalar.metric (curve_geom r)
  have hk : FiveOffsets kinetic :=
    FiveOffsets.single (d:=-2) (by unfold scalarOffset; omega) shifts_kinetic
  have hm : FiveOffsets (mass κ) :=
    FiveOffsets.single (d:=2) (by unfold scalarOffset; omega) (fun r => shifts_monomial r 2 _)
  have hb : FiveOffsets (cubic b) :=
    FiveOffsets.single (d:=3) (by unfold scalarOffset; omega) (fun r => shifts_monomial r 3 _)
  have hw : FiveOffsets (fun r => mult (gradTerm r)) :=
    FiveOffsets.single (d:=2) (by unfold scalarOffset; omega) shifts_gradient
  have hg : FiveOffsets gravity := FiveOffsets.single e₀ shifts_gravity
  have hd : FiveOffsets (fourth d) :=
    FiveOffsets.single (d:=4) (by unfold scalarOffset; omega) (fun r => shifts_monomial r 4 _)
  rw [e]
  exact ((((h₀.add hc).add (hk.add hm)).add hb).add hw).add (hg.add hd)

/-- For a prescribed proper lapse N, the compensating coordinate smearing is
N times the half-density at the output metric. It stays fixed throughout
scalar rescaling and is frozen for this single action only. -/
theorem scalar_normal_at (u : Interaction) (Λ : ℝ) (N : R) (s : ℝ) (p : Wave) (z : Q) :
    (rho s (H u Λ N p)).val z =
      (Half.halfH u Λ (N * sigma z) p).val (rescalar s z) := by
  rw [rho_eval,Half.halfH_at,show region.read (rescalar s z) Half.factor = nu z from
    fixed_nu _ _,mul_assoc,mul_comm (sigma z),nu_sigma,mul_one]

theorem scalar_normal_offsets (h : Model u κ b d) (Λ : ℝ) (N : R)
    {j : ℤ} {p : Wave} (hp : Eigen rho 1 j p) :
    Spectrum 1 (fun k => scalarOffset (k-j)) (fun s => forget (rho s (H u Λ N p))) := by
  have e : (fun s => forget (rho s (H u Λ N p))) =
      (fun s z => (Half.halfH u Λ (N * sigma z) p).val (rescalar s z)) :=
    funext fun s => funext fun z => scalar_normal_at u Λ N s p z
  rw [e]
  exact five_half h Λ (fun z => N * sigma z) j p hp

theorem scalar_normal (h : Model u κ b d) (Λ : ℝ) (N : R) :
    PreservesScalar (H u Λ N) := by
  apply PreservesScalar.from_eigen
  intro j p hp
  exact (scalar_normal_offsets h Λ N hp).mono fun _ _ => trivial

theorem scalar_frame (h : Model u κ b d) (Λ c a m : ℝ) (N : R)
    {p : Wave} (hp : p ∈ scalarPoly) :
    frame c a m (H u Λ N) p ∈ scalarPoly :=
  (scalar_normal h Λ N).frame c a m hp

#print axioms five_half
#print axioms scalar_normal_at
#print axioms scalar_normal_offsets
#print axioms scalar_normal
#print axioms scalar_frame

end ADM.Quantum.Response.Order
