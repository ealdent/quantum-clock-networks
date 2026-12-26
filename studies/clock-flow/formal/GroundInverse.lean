import ClockFlow.GroundRelation

/-! From the stationary projection and just one balanced embedding,
recover the other embedding uniquely. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Obs J} {X Y : Matrix J I ℂ}

def flipSide (G : Obs J) : Obs J := (2:ℂ) • G - 1
def partner (G : Obs J) (X : Matrix J I ℂ) := flipSide G * X

omit [Fintype J] in
theorem self_flip (h : G.IsHermitian) : (flipSide G)ᴴ = flipSide G := by
  simp [flipSide,h.eq]

theorem flip_twice (h : legal G) : flipSide G * flipSide G = 1 := by
  rw [flipSide,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,h.2]
  module

theorem invertible (G : Obs J) (h : legal G) : Reversible (flipSide G) := by
  rw [Reversible,self_flip h.1]
  exact ⟨flip_twice h,flip_twice h⟩

theorem partner_iso (g : legal G) (b : balance G X) : Images X (partner G X) := by
  refine ⟨b.1,?_,?_⟩
  · rw [partner,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (flipSide G)ᴴ,
      (invertible G g).1,Matrix.one_mul,b.1]
  rw [partner,← Matrix.mul_assoc,flipSide,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,b.2.1,b.1]
  module

theorem rebuild (g : legal G) (b : balance G X) : plane X (partner G X) = G := by
  have a : X + partner G X = (2:ℂ) • (G * X) := by
    rw [partner,flipSide,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
    abel
  have u : G * X * (Xᴴ * G) = (1/2:ℂ) • G := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc G X]
    exact b.2.2
  rw [plane,a,conjTranspose_smul,conjTranspose_mul,g.1.eq,Matrix.smul_mul,
    Matrix.mul_smul,u]
  simp only [star_ofNat]
  module

omit [DecidableEq J] [DecidableEq I] in
theorem plane_of (Z : Obs J) (e : Z * X = X)
    (a : Z * Y = Y) : Z * plane X Y = plane X Y := by
  rw [plane,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_add,e,a]

theorem recover (h : Images X Y) : partner (plane X Y) X = Y := by
  rw [partner,flipSide,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,on_left h]
  module

theorem criterion (g : legal G) :
    balance G X ↔ ∃! Y, Images X Y ∧ plane X Y = G := by
  constructor
  · intro b
    refine ⟨partner G X,⟨partner_iso g b,rebuild g b⟩,?_⟩
    rintro Y ⟨h,rfl⟩
    exact (recover h).symm
  rintro ⟨Y,⟨h,rfl⟩,_⟩
  exact balanced h

theorem still (g : legal G) : flipSide G * G = G := by
  rw [flipSide,Matrix.sub_mul,Matrix.smul_mul,g.2,Matrix.one_mul]
  module

end ClockFlow.GroundRelation
