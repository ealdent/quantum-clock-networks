import TorusHamiltonTest

/-!
# A smooth tensor representing the full shifted ADM momentum equation

The differentiated field is the metric. The independent momentum P is
held fixed, so the physical momentum π = c dV + P varies with the metric.
The Euler operator transfers all spatial derivatives off the test tensor.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter LatticeLift
open LatticeShear (generator)
open EinsteinKinetic (MatJet)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

namespace Force

/-- The local expression for the physical momentum with P held fixed. -/
def physical (c : ℝ) (P : Tensor R) : Tensor L := fun i j =>
  c • region.momenta metric.v (some (i,j)) + region.constant (P i j)

theorem read_physical (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (i j : I) :
    region.read z (physical c P i j) = (initial z c P hp).P i j := by
  rw [physical,map_add,map_smul,Region.read_const]
  exact congrArg (fun a : R => c • a + P i j)
    (congrFun (metric_volume_mom z) (some (i,j)))

def localState (c : ℝ) (P : Tensor R) (hp : Sym P) : State L :=
  ⟨physical c P,fun i j => region.extForm fun z => by
    rw [read_physical c z P hp,read_physical c z P hp,(initial z c P hp).sym i j],0,0,0,0⟩

def drag (X : Vec R) : Tensor L :=
  lie region.space (fun i => region.constant (X i)) metric.q

theorem read_drag (z : Q) (X : Vec R) (i j : I) :
    region.read z (drag X i j) = lie chart X (g z).q i j := by
  simp only [drag,lie,map_sum,map_add,map_mul,Region.read_const,Region.read_space,read_q]

/-- One local density on the entire positive metric region. -/
def density (c : ℝ) (P : Tensor R) (hp : Sym P) (N : R) (X : Vec R) : L :=
  region.constant N * metric.energy (localState c P hp) (minimal (3*c^2/16)) +
    pair (physical c P) (drag X)

theorem read_energy (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (p : Coupling) :
    region.read z (metric.energy (localState c P hp) p) =
      (g z).energy (initial z c P hp) p := by
  have hπ (i j : I) : region.read z ((localState c P hp).P i j) =
      (initial z c P hp).P i j := read_physical c z P hp i j
  have hφ : region.read z (localState c P hp).φ = (initial z c P hp).φ :=
    map_zero (region.read z)
  have hρ : region.read z (localState c P hp).ρ = (initial z c P hp).ρ :=
    map_zero (region.read z)
  have hV : region.read z (localState c P hp).V = (initial z c P hp).V :=
    map_zero (region.read z)
  simp only [Metric.energy,Metric.kinetic,Metric.tau,Metric.normGrad,pair,both,outer,
    grad,half,constR,map_add,map_sub,map_mul,map_pow,map_sum,map_ofNat,
    AlgHom.commutes,Region.read_space,read_q,read_b,read_v,read_w,scalar_read,hπ,hφ,hρ,hV]

theorem value (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (N : R) (X : Vec R) :
    avg (region.read z (density c P hp N X)) = generator c N X P hp z := by
  have hρ : (initial z c P hp).ρ = 0 := rfl
  rw [density,map_add,map_mul,Region.read_const,read_energy,map_add]
  simp only [generator,Metric.H,Metric.D,integral,hρ,zero_mul,add_zero,pair,
    map_sum,map_mul,read_physical c z P hp,read_drag]

end Force

/-- Rate of the shifted momentum, as a genuine smooth periodic tensor.
All nine slots use the full tensor pairing, including off-diagonal slots. -/
def momentumRate (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (N : R) (X : Vec R) :
    Tensor R := -(unpack (region.mom z (Force.density c P hp N X))).1

theorem momentumRate_sym (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (N : R) (X : Vec R) :
    Sym (momentumRate c z P hp N X) :=
  fun i j => congrArg Neg.neg (momentum_symmetric z (Force.density c P hp N X) i j)

theorem momentumRate_pair (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) (A : Tensor R) :
    avg (pair (momentumRate c z P hp N X) A) =
      -avg (region.velocity z (Force.density c P hp N X) (pack (A,0))) := by
  rw [Region.euler,pairing_unpack,unpack_pack,Symbol.test,Symbol.contract,mul_zero,add_zero]
  have neg (B : Tensor R) : pair (-B) A = -pair B A := by
    rw [← zero_sub B,sub_pair,zero_pair,zero_sub]
  rw [momentumRate,neg,map_neg]
  rfl

/-- This derivative exists even before restricting A to symmetric tests.
The metric region projects any antisymmetric part out of the variation. -/
theorem frozen_hasDerivAt (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) (A : Tensor R) :
    HasDerivAt (fun t => generator c N X P hp (region.move z (pack (A,0)) t))
      (-avg (pair (momentumRate c z P hp N X) A)) 0 := by
  rw [momentumRate_pair,neg_neg]
  simp_rw [← Force.value]
  exact (region.jet z _ _).base.average

theorem kick_eq (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) (A : Tensor R) :
    kick c z P hp N X A = avg (pair (momentumRate c z P hp N X) A) := by
  rw [kick,(frozen_hasDerivAt c z P hp N X A).deriv,neg_neg]

/-- Symmetric tests determine the entire symmetric rate. -/
theorem momentumRate_unique {c : ℝ} {z : Q} {P : Tensor R} {hp : Sym P}
    {N : R} {X : Vec R} {T : Tensor R} (hT : Sym T)
    (h : ∀ A, Sym A → avg (pair T A) = kick c z P hp N X A) :
    T = momentumRate c z P hp N X := by
  let B := T - momentumRate c z P hp N X
  have hb : Sym B := fun i j => congrArg₂ (· - ·) (hT i j)
    (momentumRate_sym c z P hp N X i j)
  have he : pack (B,0) = 0 := by
    apply pairing_separates
    intro v
    have e := h (unpack (Wheeler.project region.flip v)).1 (project_sym v)
    rw [kick_eq] at e
    have hv : pairing (pack (B,0)) (Wheeler.project region.flip v) = 0 := by
      rw [pairing_unpack,unpack_pack,Symbol.test,Symbol.contract,zero_mul,add_zero]
      change avg (pair B _) = 0
      unfold B
      rw [sub_pair,map_sub,e,sub_self]
    rwa [← pairing_project,project_pack _ hb] at hv
  exact sub_eq_zero.mp (show B = 0 from funext fun i =>
    funext fun j => congrFun he (some (i,j)))

#print axioms momentumRate_unique
#print axioms Force.value
#print axioms momentumRate_sym
#print axioms momentumRate_pair
#print axioms frozen_hasDerivAt
#print axioms kick_eq
end ADM.Quantum.TorusModuli.Hamilton
