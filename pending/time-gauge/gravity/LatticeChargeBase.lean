import TensorFormBasis
import LatticeTTSymbol

/-! # The three translation generators of the actual ADM spatial constraint

One site comprises one forward wave vector, one polarization and both
real quadratures. Including a site permits a zero coefficient in either
quadrature. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

abbrev Site := Ray × Fin 2
abbrev Data := Index → ℝ

def idx (i : Site) (b : Fin 2) : Index := (i.1,i.2,b)

def sectionField (i : Site) (x : Data) : Fields J :=
  x (idx i 0) • vector (idx i 0) + x (idx i 1) • vector (idx i 1)

def synth (S : Finset Site) (x : Data) : Fields J :=
  ∑ i ∈ S, sectionField i x

def angular (i : Site) (x P : Data) : ℝ :=
  x (idx i 0) * P (idx i 1) - x (idx i 1) * P (idx i 0)

def charge (S : Finset Site) (x P : Data) (j : I) : ℝ :=
  ∑ i ∈ S, (i.1.val j : ℝ) * angular i x P

def axisShift (j : I) : Vec R := Positivity.axisShift j 1

def partialField (j : I) : Module.End ℝ (Fields J) where
  toFun v := fun i => chart.d j (v i)
  map_add' v w := by funext i; exact map_add (chart.d j) _ _
  map_smul' t v := by funext i; exact map_smul (chart.d j).toLinearMap t (v i)

/-- Canonical momentum paired with the full spatial Lie derivative. -/
def spatial (z : Q) (P : Fields J) (X : Vec R) : ℝ := pairing P ((tangent X).X z)

/-- Agreement with the ADM momentum constraint on any symmetric canonical
momentum. The potential slots of the state do not occur in this constraint. -/
theorem spatial_eq (z : Q) (P : Fields J) (X : Vec R) (h : Sym (unpack P).1)
    (U Uφ : R) :
    spatial z P X = (g z).D ⟨(unpack P).1,h,phi z,(unpack P).2,U,Uφ⟩ integral X := by
  rw [spatial,tangent_X,pairing_unpack,unpack_pack]
  rfl

theorem spatial_move (z : Q) (P : Fields J) (X : Vec R) (c : ℝ) :
    spatial z (movedMomentum c z P) X = spatial z P X := by
  have h : pairing (HJ.momentumAt z HJ.volume) ((tangent X).X z) = 0 :=
    congrFun (congrArg Subtype.val (HJ.static_volume X)) z
  rw [spatial,spatial,movedMomentum,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,h,smul_zero,zero_add]

theorem axis_lie (j : I) (z : Q) :
    (tangent (axisShift j)).X z = partialField j z.val := by
  rw [tangent_X]
  funext l
  rcases l with _ | ⟨a,b⟩
  · change chart.dir (Positivity.axisShift j 1) (phi z) = chart.d j (phi z)
    rw [Positivity.axis_dir,one_mul]
  change lie chart (axisShift j) (g z).q a b = chart.d j ((g z).q a b)
  have e (i l : I) : chart.d i (axisShift j l) = 0 := by
    simp only [axisShift,Positivity.axisShift]
    split <;> simp [Derivation.map_one_eq_zero]
  simp only [lie,e,mul_zero,add_zero]
  simp [axisShift,Positivity.axisShift,ite_mul]

theorem spatial_axis (j : I) (z : Q) (P : Fields J) :
    spatial z P (axisShift j) = pairing P (partialField j z.val) := by
  rw [spatial,axis_lie]

theorem background_fixed (s : ℝ) (j : I) :
    partialField j (rescale s background).val = 0 := by
  funext l
  rcases l with _ | ⟨a,b⟩
  · exact map_zero (chart.d j)
  change chart.d j ((g (rescale s background)).q a b) = 0
  rw [HJ.scaledOrigin_q,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    Derivation.leibniz,d_const]
  simp only [delta]
  split <;> simp [Derivation.map_one_eq_zero]

theorem projected_vector (i : Index) : project region.flip (vector i) = vector i :=
  project_pack _ (LatticeTT.tensor_sym _ (LatticeTT.pol_tt
    (TensorForm.forward_ne i.1.property) _).1 _)

theorem projected_synth (S : Finset Site) (x : Data) :
    project region.flip (synth S x) = synth S x := by
  simp only [synth,sectionField,map_sum,map_add,map_smul,projected_vector]

theorem first_shift (s : ℝ) (S : Finset Site) (P : Data) (X : Vec R) :
    spatial (rescale s background) (Real.exp (-s) • synth S P) X = 0 := by
  have e (i : Index) :
      spatial (rescale s background) (Real.exp (-s) • vector i) X = 0 :=
    LatticeTT.dual_shift s (TensorForm.forward_ne i.1.property)
      (LatticeTT.pol_tt (TensorForm.forward_ne i.1.property) _) _ X
  simp only [spatial,map_smul,LinearMap.smul_apply,smul_eq_mul] at e ⊢
  have f (i : Index) : pairing (vector i) ((tangent X).X (rescale s background)) = 0 :=
    (mul_eq_zero.mp (e i)).resolve_left (Real.exp_pos _).ne'
  simp only [synth,sectionField,map_sum,map_add,map_smul,LinearMap.sum_apply,
    LinearMap.add_apply,LinearMap.smul_apply,f,smul_zero,zero_add,Finset.sum_const_zero,mul_zero]

#print axioms spatial_eq
#print axioms spatial_move
#print axioms axis_lie
#print axioms background_fixed
#print axioms first_shift
end ADM.Quantum.LatticeCharge
