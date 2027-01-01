import TorusModuli
import ScaleTTSelection

/-! # Coherent coordinates for homogeneous shear and the circular tensor modes -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

abbrev Mode (S : Finset Site) := Fin 5 ⊕ ScaleTT.Mode S
abbrev Occ (S : Finset Site) := Multiset (Mode S)
abbrev Width := {ρ : ℝ // 0 < ρ}

variable {S T : Finset Site} {s t c r : ℝ} (b : ScaleTT.Frame) (ρ : Width)

def wavePhase (S : Finset Site) : Phase (Mode S) →L[ℝ] Phase (ScaleTT.Mode S) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1,fun i => z.2 (.inr i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def shearQ (z : Mode S → ℂ) : Hom := fun i =>
  Real.sqrt 2 * b.unit / ρ.val * (z (.inl i)).re

def shearP (z : Mode S → ℂ) : Hom := fun i =>
  Real.sqrt 2 * b.unit * ρ.val * (z (.inl i)).im

/-- The product of the two conversion factors is independent of the shear width. -/
theorem shear_scale (z w : Mode S → ℂ) (i : Fin 5) :
    shearQ b ρ z i * shearP b ρ w i =
      2 * b.hbar * (z (.inl i)).re * (w (.inl i)).im := by
  have hp := ρ.property
  rw [shearQ,shearP,ScaleTT.Frame.hbar]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

def decode (S : Finset Site) : Phase (Mode S) →L[ℝ] Input S :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z =>
      (z.1,(shearQ b ρ z.2,(b.decode S (wavePhase S z)).2.1),
        (shearP b ρ z.2,(b.decode S (wavePhase S z)).2.2))
    map_add' := by
      intro v w
      simp only [map_add,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;>
        funext i <;> simp [shearQ,shearP,mul_add]
    map_smul' := by
      intro y v
      simp only [map_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;>
        funext i <;> simp [shearQ,shearP] <;> ring }

theorem decode_apply (z : Phase (Mode S)) :
    decode b ρ S z = (z.1,(shearQ b ρ z.2,(b.decode S (wavePhase S z)).2.1),
      (shearP b ρ z.2,(b.decode S (wavePhase S z)).2.2)) := rfl

@[simp] theorem decode_waves (z : Phase (Mode S)) :
    TorusModuli.waves S (decode b ρ S z) = b.decode S (wavePhase S z) := rfl

@[simp] theorem wavePhase_origin (r : ℝ) :
    wavePhase S (origin r) = origin r := rfl

@[simp] theorem decode_origin (r : ℝ) :
    decode b ρ S (origin r) = (r,0,0) := by
  rw [decode_apply,wavePhase_origin,b.decode_origin]
  have hq : shearQ b ρ (0 : Mode S → ℂ) = 0 := by ext i; simp [shearQ]
  have hp : shearP b ρ (0 : Mode S → ℂ) = 0 := by ext i; simp [shearP]
  change (r,(shearQ b ρ (0 : Mode S → ℂ),0),(shearP b ρ (0 : Mode S → ℂ),0)) = _
  rw [hq,hp]
  rfl

def radial (z : Phase (Mode S)) : ℝ := ∑ i, Complex.normSq (z.2 i)

variable (u : TorusModuli.Chart S s c)

def kernel (z : Phase (Mode S)) : ℂ :=
  ↑(Real.exp (radial z) * u.H (decode b ρ S z))

def matrix (r : ℝ) : Occ S → Occ S → ℂ := entry (kernel b ρ u) r

theorem radial_smooth (S : Finset Site) : ContDiff ℝ ∞ (radial (S:=S)) := by
  unfold radial
  simp only [Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fun_prop

theorem kernel_smooth {z : Phase (Mode S)} (h : Inside s u.t (decode b ρ S z)) :
    ContDiffAt ℝ ∞ (kernel b ρ u) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z (((radial_smooth S).contDiffAt.exp).mul
    ((u.analytic_at h).contDiffAt.comp z (decode b ρ S).contDiff.contDiffAt))

theorem kernel_origin_smooth (h : Inside s u.t ((r,0,0) : Input S)) :
    ContDiffAt ℝ ∞ (kernel b ρ u) (origin r) :=
  kernel_smooth b ρ u (by rwa [decode_origin])

theorem kernel_real (z : Phase (Mode S)) : conj (kernel b ρ u z) = kernel b ρ u z :=
  Complex.conj_ofReal _

theorem matrix_hermitian (h : Inside s u.t ((r,0,0) : Input S)) (μ ν : Occ S) :
    matrix b ρ u r μ ν = conj (matrix b ρ u r ν μ) :=
  hermitian (kernel_origin_smooth b ρ u h) (Eventually.of_forall (kernel_real b ρ u)) μ ν

theorem matrix_smooth (h : Inside s u.t ((r,0,0) : Input S)) (μ ν : Occ S) :
    ContDiffAt ℝ ∞ (fun y => matrix b ρ u y μ ν) r :=
  entry_smooth (kernel_origin_smooth b ρ u h) μ ν

#print axioms shear_scale
#print axioms decode_origin
#print axioms kernel_origin_smooth
#print axioms matrix_hermitian
#print axioms matrix_smooth

end ADM.Quantum.TorusQuantum
