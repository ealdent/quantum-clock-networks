import TorusShearLiftWeak
import TorusMetricPath
import TorusAtlasProjectUnits
import TorusHomogeneousRead

/-! # Exact translation of normalized amplitudes along the full torus chart -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open Filter
open scoped Topology
open TorusModuli (basis basis_pair)
open TorusAtlas (Atlas Ball Coord probe frame line shearUnit)

theorem basis_sym (i : Fin 5) : ADM.Sym (basis i) :=
  (TorusModuli.uniform_probe (Pi.single i 1)).sym

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Positions D} {K F : Op D} {Q₀ : Tensor R → Op D}

def shapeP (K F : Op D) (Q₀ : Tensor R → Op D) (r : ℝ) (i : Fin 5) :=
  (Real.exp (2*r):ℂ) • build K F Q₀ (basis i)

def shapeQ (Q₀ : Tensor R → Op D) (r : ℝ) (i : Fin 5) :=
  (Real.exp (2*r):ℂ)⁻¹ • Q₀ (basis i)

theorem MetricRule.sharp (m : MetricRule ρ K F Q₀) (r : ℝ) (i j : Fin 5) :
    move (shapeP K F Q₀ r i) (shapeQ Q₀ r j) = if i = j then 1 else 0 := by
  have h : (Real.exp (2*r):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [shapeP,shapeQ,smul_move,move_smul,smul_inv_smul₀ h,m.position_rate (basis_sym i),
    basis_pair]
  by_cases hi : i=j
  · rw [if_pos hi,if_pos hi.symm,Complex.ofReal_one,one_smul]
  · rw [if_neg hi,if_neg (Ne.symm hi),Complex.ofReal_zero,zero_smul]

/-- At variable scale an inverse is unnecessary. The scale factor commutes
with each unnormalized translation. -/
def sizeOp (Q₀ : Tensor R → Op D) := (1/3:ℂ) • Q₀ delta

theorem MetricRule.scale (m : MetricRule ρ K F Q₀) (i : Fin 5) :
    move (build K F Q₀ (basis i)) (sizeOp Q₀) = 0 := by
  have e : pair delta (basis i) = 0 := (TorusModuli.uniform_probe (Pi.single i 1)).trace
  rw [sizeOp,move_smul,m.position_rate (basis_sym i),e,map_zero,Complex.ofReal_zero,
    zero_smul,smul_zero]

theorem MetricRule.normalized (m : MetricRule ρ K F Q₀) (i j : Fin 5) {Y : Op D}
    (hY : sizeOp Q₀ * Y = Q₀ (basis j)) (hv : move (sizeOp Q₀) Y = 0) :
    move (sizeOp Q₀ * build K F Q₀ (basis i)) Y = if i=j then 1 else 0 := by
  have e := m.position_rate (basis_sym i) (basis j)
  rw [← hY,move_mul,m.scale,zero_mul,zero_add,basis_pair] at e
  rw [mul_move,hv,zero_mul,add_zero,e]
  by_cases hi : i=j
  · rw [if_pos hi,if_pos hi.symm,Complex.ofReal_one,one_smul]
  · rw [if_neg hi,if_neg (Ne.symm hi),Complex.ofReal_zero,zero_smul]

def positions (A : Tensor R) := mult (position A)
def detOp := mult (det metric.q)
def normalOp (u : Interaction) (Λ : ℝ) := H u Λ 1

theorem coordinate_deriv (ψ : Wave) (z : Q) (A : Tensor R) :
    HasDerivAt (fun t => ψ.val (region.move z (pack (A,0)) t))
      (Complex.I * (Calculus.D (shiftA A) ψ).val z) 0 := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  rw [Calculus.D_wave]
  change HasDerivAt (fun t => Domain.amp region.calculus.value a b (region.move z _ t))
    (Complex.I * (-Complex.I * Domain.amp _ _ _ z)) 0
  rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  have e (p : Poly L) :
      HasDerivAt (fun t => Poly.ev (region.calculus.value (region.move z (pack (A,0)) t)) p)
        (Poly.ev (region.calculus.value z) (Poly.delta (shiftA A).S p)) 0 := by
    rw [region.calculus.delta_value z _ _ ((shiftA A).value z),shiftA_X]
    exact region.calculus.first z _ p
  exact (e a).ofReal_comp.add ((e b).ofReal_comp.const_mul Complex.I)

variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)

/-- General inhomogeneous TT variations on the constraint chart.
Momentum corrections enter via the chart, and the ADM tests read only q,φ. -/
theorem atlas_deriv (hd : Ball s u.t d) (x p : Coord) (ψ : Wave)
    (V : Interaction) (Λ : ℝ) :
    HasDerivAt (fun t => ψ.val (u.z (line d x p t)))
      (Complex.I * (build (normalOp V Λ) detOp positions (probe d x) ψ).val (u.z d)) 0 := by
  have hs : ADM.Sym (probe d x) := by
    intro i j
    simp only [probe,Pi.smul_apply,(TorusAtlas.frame_free x).sym i j]
  rw [normalOp,detOp,show positions = (fun B => mult (position B)) from rfl,
    actual_build _ _ hs]
  apply (coordinate_deriv ψ (u.z d) (probe d x)).congr_of_eventuallyEq
  filter_upwards [TorusAtlas.physical_line u hd x p] with t ht
  rw [ht]

theorem scale_build (V : Interaction) (Λ : ℝ) (hA : ADM.Sym A) (b : ℝ) :
    build (normalOp V Λ) detOp positions (b • A) =
      (b:ℂ) • build (normalOp V Λ) detOp positions A := by
  have hb : ADM.Sym (b • A) := fun i j => congrArg (b • ·) (hA i j)
  rw [normalOp,detOp,show positions = (fun B => mult (position B)) from rfl,
    actual_build _ _ hb,actual_build _ _ hA]
  apply shift_scale
  intro z
  rw [shiftA_X,shiftA_X]
  funext j
  cases j with
  | none => exact (smul_zero b : b • (0:R) = 0).symm
  | some _ => rfl

theorem shear_deriv (hd : Ball s u.t d) (i : Fin 5) (ψ : Wave) (V : Interaction) (Λ : ℝ) :
    HasDerivAt (fun t => ψ.val (u.z (line d (shearUnit i) 0 t)))
      (Complex.I * (shapeP (normalOp V Λ) detOp positions d.1 i ψ).val (u.z d)) 0 := by
  have a : shapeP (normalOp V Λ) detOp positions d.1 i =
      build (normalOp V Λ) detOp positions (probe d (shearUnit i)) := by
    unfold shapeP TorusAtlas.probe
    rw [TorusAtlas.Project.frame_shear i,scale_build V Λ (basis_sym i)]
  rw [a]
  exact atlas_deriv u hd (shearUnit i) 0 ψ V Λ

theorem shear_read (hd : Ball s u.t d) (i : Fin 5) (ψ : Wave) :
    (shapeQ positions d.1 i ψ).val (u.z d) = (d.2.1.1 i : ℂ) * ψ.val (u.z d) := by
  have v : region.calculus.value (u.z d) (position (basis i)) =
      Real.exp (2*d.1) * d.2.1.1 i := by
    change avg (region.read _ _) = _
    rw [position_read]
    exact u.q_hom hd i
  rw [shapeQ,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    positions,mult_apply,v,Complex.ofReal_mul,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),one_mul]

theorem shear_vacuum (hd : Ball s u.t d) (i : Fin 5) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let y := line d (shearUnit i) 0 t
      Ball s u.t y ∧ y.1 = d.1 ∧
      (LatticeExact.Vacuum c (u.z y) (u.W y) ↔ LatticeExact.Vacuum c (u.z d) (u.W d)) := by
  filter_upwards [TorusAtlas.line_inside u hd (shearUnit i) 0] with t ht
  refine ⟨ht,TorusAtlas.line_scale _ _ _,?_⟩
  rw [u.vacuum_series ht,u.vacuum_series hd]
  simp [TorusAtlas.line,shearUnit]

#print axioms MetricRule.sharp
#print axioms MetricRule.normalized
#print axioms atlas_deriv
#print axioms shear_deriv
#print axioms shear_read
#print axioms shear_vacuum

end ADM.Quantum.ShearLift
