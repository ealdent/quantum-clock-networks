import TorusNoether

/-! # A rotating transverse block on the three-torus

The coordinate along the screw is x₀. The transverse eigenvalues
are a+b and a−b, and a principal axis makes an angle x₀/2.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

def constField (r : ℝ) : R := constR R r

@[simp] theorem eval_constField (r : ℝ) (p : Point) : eval p (constField r) = r := rfl
@[simp] theorem d_constField (r : ℝ) (i : I) : chart.d i (constField r) = 0 :=
  Derivation.map_algebraMap _ _

def screw (h a b : ℝ) : Tensor R :=
  ![![constField h,0,0],
    ![0,constField a + constField b * cs 0,constField b * sn 0],
    ![0,constField b * sn 0,constField a - constField b * cs 0]]

def Scalar (x : R) := ∃ r, x = constField r
def Shape (A : Tensor R) := ∃ h a b, A = screw h a b

theorem scalar_iff : Scalar x ↔ ∀ p : Point, eval p x = eval 0 x := by
  constructor
  · rintro ⟨r,rfl⟩ p; rfl
  · intro he; exact ⟨eval 0 x,eval_ext he⟩

theorem scalar_const (r : ℝ) : Scalar (constField r) := ⟨r,rfl⟩
theorem scalar_zero : Scalar 0 := ⟨0,by apply eval_ext; simp⟩
theorem scalar_one : Scalar 1 := ⟨1,by apply eval_ext; simp⟩
theorem scalar_half : Scalar (half R) := ⟨1/2,rfl⟩
theorem Scalar.add (hx : Scalar x) (hy : Scalar y) : Scalar (x+y) := by
  rw [scalar_iff] at *
  intro p; rw [map_add,map_add,hx p,hy p]
theorem Scalar.mul (hx : Scalar x) (hy : Scalar y) : Scalar (x*y) := by
  rw [scalar_iff] at *
  intro p; rw [map_mul,map_mul,hx p,hy p]
theorem Scalar.sub (hx : Scalar x) (hy : Scalar y) : Scalar (x-y) := by
  rw [scalar_iff] at *
  intro p; rw [map_sub,map_sub,hx p,hy p]
theorem Scalar.scale (hx : Scalar x) (r : ℝ) : Scalar (r • x) := by
  rw [scalar_iff] at *
  intro p; rw [map_smul,map_smul,hx p]
theorem Scalar.spatial (hx : Scalar x) (i : I) : chart.d i x = 0 := by
  obtain ⟨r,rfl⟩ := hx
  exact d_constField _ _

theorem screw_shape (h a b : ℝ) : Shape (screw h a b) := ⟨h,a,b,rfl⟩

theorem screw_sym (h a b : ℝ) : Sym (screw h a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Shape.sym (ha : Shape A) : Sym A := by
  obtain ⟨h,a,b,rfl⟩ := ha
  exact screw_sym _ _ _

theorem screw_zero : screw 0 0 0 = 0 := by
  funext i j; apply eval_ext; intro p
  fin_cases i <;> fin_cases j <;> simp [screw]

theorem screw_delta : screw 1 1 0 = delta := by
  funext i j; apply eval_ext; intro p
  fin_cases i <;> fin_cases j <;> simp [screw,delta]

theorem shape_zero : Shape 0 := ⟨0,0,0,screw_zero.symm⟩
theorem shape_delta : Shape delta := ⟨1,1,0,screw_delta.symm⟩

theorem screw_add (h a b k d e : ℝ) :
    screw h a b + screw k d e = screw (h+k) (a+d) (b+e) := by
  funext i j; apply eval_ext; intro p
  fin_cases i <;> fin_cases j <;> simp [screw] <;> ring

theorem screw_scale (r h a b : ℝ) :
    r • screw h a b = screw (r*h) (r*a) (r*b) := by
  funext i j; apply eval_ext; intro p
  fin_cases i <;> fin_cases j <;> simp [screw] <;> ring

theorem Shape.add (ha : Shape A) (hb : Shape B) : Shape (A+B) := by
  obtain ⟨h,a,b,rfl⟩ := ha; obtain ⟨k,d,e,rfl⟩ := hb
  exact ⟨_,_,_,screw_add ..⟩

theorem Shape.scale (ha : Shape A) (r : ℝ) : Shape (r • A) := by
  obtain ⟨h,a,b,rfl⟩ := ha
  exact ⟨_,_,_,screw_scale ..⟩

theorem Shape.sub (ha : Shape A) (hb : Shape B) : Shape (A-B) := by
  have e : (-1:ℝ) • B = -B := by
    funext i j; apply eval_ext; intro p; simp
  rw [sub_eq_add_neg,← e]
  exact ha.add (hb.scale (-1))

theorem Shape.smul (ha : Shape A) (hx : Scalar x) : Shape (x • A) := by
  obtain ⟨r,rfl⟩ := hx
  exact (show constField r • A = r • A by
    funext i j; exact (Algebra.smul_def _ _).symm).symm ▸ ha.scale r

#print axioms screw_add
#print axioms screw_scale
#print axioms Shape.smul

end ADM.Quantum.TorusAtlas.Helix
