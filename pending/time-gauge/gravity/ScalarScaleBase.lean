import ResponseConjugate

/-! # The independent scalar dilation group on the full polynomial wave domain -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

def rescalar (s : ℝ) (z : Q) : Q := fixed z (Real.exp s • phi z)

theorem rescalar_metric (s : ℝ) (z : Q) : g (rescalar s z) = g z := rfl
theorem rescalar_phi (s : ℝ) (z : Q) : phi (rescalar s z) = Real.exp s • phi z := rfl

theorem rescalar_add (s t : ℝ) (z : Q) :
    rescalar t (rescalar s z) = rescalar (s+t) z := by
  apply Subtype.ext
  rw [← data_eq,← data_eq (rescalar (s+t) z),rescalar_metric,rescalar_metric,
    rescalar_metric,rescalar_phi,rescalar_phi,rescalar_phi,smul_smul,← Real.exp_add,
    add_comm t s]

theorem rescalar_zero (z : Q) : rescalar 0 z = z := by
  apply Subtype.ext
  rw [← data_eq,← data_eq z,rescalar_metric,rescalar_phi,Real.exp_zero,one_smul]

theorem rescalar_path (s t : ℝ) (z : Q) :
    path (rescalar s z) t = rescalar s (path z t) := by
  apply Subtype.ext
  rw [← data_eq,← data_eq (rescalar s (path z t)),path_q,path_phi,rescalar_metric,
    rescalar_phi,rescalar_metric,rescalar_phi,path_q,path_phi,smul_comm]

theorem scalarLabel_exists (s : ℝ) (a : L) :
    ∃ b : L, ∀ z, region.read z b = region.read (rescalar s z) a := by
  apply form_subst (rescalar s) _ a
  rintro (_|⟨i,j⟩)
  · exact ⟨Real.exp s • scalar,fun z => by rw [map_smul,read_scalar]; rfl⟩
  · exact ⟨metric.q i j,fun z => by rw [read_q]; rfl⟩

def scalarLabel (s : ℝ) (a : L) : L := (scalarLabel_exists s a).choose

theorem scalarLabel_read (s : ℝ) (a : L) (z : Q) :
    region.read z (scalarLabel s a) = region.read (rescalar s z) a :=
  (scalarLabel_exists s a).choose_spec z

theorem scalarLabel_value (s : ℝ) (a : L) (z : Q) :
    v₀ z (scalarLabel s a) = v₀ (rescalar s z) a :=
  congrArg avg (scalarLabel_read s a z)

def relabelScalar (s : ℝ) : Poly L → Poly L
  | .atom a => .atom (scalarLabel s a)
  | .lit c => .lit c
  | .mul f g => .mul (relabelScalar s f) (relabelScalar s g)
  | .add f g => .add (relabelScalar s f) (relabelScalar s g)

theorem relabelScalar_ev (s : ℝ) (z : Q) (p : Poly L) :
    Poly.ev (v₀ z) (relabelScalar s p) = Poly.ev (v₀ (rescalar s z)) p := by
  induction p <;> simp only [relabelScalar,Poly.ev,scalarLabel_value, *]

theorem rho_mem (s : ℝ) (p : Wave) :
    (fun z => p.val (rescalar s z)) ∈ Domain.space region.calculus.value := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  have h : (fun z => (Domain.wave region.calculus.value a b).val (rescalar s z)) =
      (Domain.wave region.calculus.value (relabelScalar s a) (relabelScalar s b)).val := by
    funext z
    simp only [Domain.wave,Domain.amp,relabelScalar_ev]
  rw [h]
  exact Subtype.property _

def rho (s : ℝ) : Op where
  toFun p := ⟨fun z => p.val (rescalar s z),rho_mem s p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rho_at (s : ℝ) (p : Wave) (z : Q) :
    (rho s p).val z = p.val (fixed z (Real.exp s • phi z)) := rfl

theorem rho_eval (s : ℝ) (p : Wave) (z : Q) :
    (rho s p).val z = p.val (rescalar s z) := rfl

theorem rho_wave (s : ℝ) (p q : Poly L) :
    rho s (Domain.wave region.calculus.value p q) =
      Domain.wave region.calculus.value (relabelScalar s p) (relabelScalar s q) := by
  apply Subtype.ext
  funext z
  rw [rho_eval]
  simp only [Domain.wave,Domain.amp,relabelScalar_ev]

theorem rho_add (s t : ℝ) : rho (s+t) = rho s * rho t := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  exact congrArg p.val (rescalar_add s t z).symm

theorem rho_zero : rho 0 = 1 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  exact congrArg p.val (rescalar_zero z)

theorem rho_inverse (s : ℝ) : rho s * rho (-s) = 1 := by
  rw [← rho_add,add_neg_cancel,rho_zero]

theorem rho_pre (s t : ℝ) : rho s * pre t = pre t * rho s := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  exact congrArg p.val (rescalar_path s t z)

#print axioms rho_at
#print axioms rho_wave
#print axioms rho_add
#print axioms rho_zero
#print axioms rho_inverse
#print axioms rho_pre

end ADM.Quantum.Response.Order
