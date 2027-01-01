import GowdyVolumeUVGlobal
import GowdyHistoryWeakUnique

/-! # Dense invariant dynamics and weak uniqueness for all signed states -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}

def regularHistory (s : ℝ) : Dynamics State :=
  inFrameHistory (show Continuous (fun t : ℝ => s*t) by fun_prop)

theorem regularHistory_apply (s a b : ℝ) (x : State) :
    (regularHistory s).U a b x = orbit s a x b := rfl

theorem regular_domain (s a : ℝ) :
    (regularHistory s).StrongDomain a (allData s a) :=
  fun _ hx => (mem_allData.mp hx) a

def hamiltonian (s a : ℝ) : LinearPMap ℂ State State :=
  (regularHistory s).generator a (allData s a) (regular_domain s a)

theorem hamiltonian_dense (s a : ℝ) :
    Dense ((hamiltonian s a).domain : Set State) := allData_dense s a

theorem hamiltonian_symmetric (s a : ℝ) :
    (hamiltonian s a).IsFormalAdjoint (hamiltonian s a) :=
  (regularHistory s).generator_symmetric a _ (regular_domain s a)

theorem hamiltonian_closable (s a : ℝ) : (hamiltonian s a).IsClosable :=
  (regularHistory s).generator_closable a _ (regular_domain s a) (allData_dense s a)

theorem hamiltonian_apply (s a : ℝ) (x : allData s a) :
    hamiltonian s a x = Complex.I • deriv (orbit s a x.val) a := rfl

theorem schrodinger {x : State} (hx : x ∈ allData s a) (b : ℝ) :
    HasDerivAt (orbit s a x)
      ((-Complex.I) • hamiltonian s b ⟨orbit s a x b,(orbit_mem s a b x).mpr hx⟩) b := by
  rw [hamiltonian_apply]
  dsimp only
  rw [orbit_restart,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact (mem_allData.mp hx b).hasDerivAt

theorem generates (s : ℝ) : (regularHistory s).Generates (hamiltonian s) where
  dense := hamiltonian_dense s
  strong a z b := ⟨(orbit_mem s a b z.val).mpr z.property,
    schrodinger (s := s) (a := a) (x := z.val) z.property b⟩

theorem weak_iff (s a : ℝ) (y : ℝ → State) :
    Dynamics.Weak (hamiltonian s) y ↔ ∀ b, y b = orbit s a (y a) b :=
  (generates s).weak_iff a y

theorem hamiltonian_packets (s A : ℝ) (f : Product.Word ground)
    (hf : ∀ n, ∃ z, f.val n = ray z) (p : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 p) ∧
      ∀ (N : ℕ) (b : ℝ), ∃ h : orbit s A (tensor (g N) (Product.ket f)) b ∈ allData s b,
        ∀ᵐ k : ℝ, Tendsto (fun J => (Complex.I * g N k) • velocity s k A b f J) atTop
          (𝓝 (hamiltonian s b ⟨orbit s A (tensor (g N) (Product.ket f)) b,h⟩ k)) := by
  obtain ⟨g,hg,_,hm⟩ := global_packets s A hf p
  refine ⟨g,hg,fun N b => ⟨(orbit_mem ..).mpr (hm N).1,?_⟩⟩
  rw [hamiltonian_apply]
  dsimp only
  rw [orbit_restart]
  filter_upwards [(hm N).2 b,Lp.coeFn_smul Complex.I (deriv
    (orbit s A (tensor (g N) (Product.ket f))) b)] with k hk hs
  rw [hs,Pi.smul_apply]
  exact (hk.const_smul Complex.I).congr fun J => smul_smul _ _ _

#print axioms regularHistory
#print axioms regularHistory_apply
#print axioms regular_domain
#print axioms hamiltonian
#print axioms hamiltonian_dense
#print axioms hamiltonian_symmetric
#print axioms hamiltonian_closable
#print axioms hamiltonian_apply
#print axioms schrodinger
#print axioms generates
#print axioms weak_iff
#print axioms hamiltonian_packets

end ADM.Gowdy.VolumeUV
