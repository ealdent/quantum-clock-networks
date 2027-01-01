import LieCompressReflect

/-! # Putting the prescribed moments in the standard first coordinates -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

variable {E H ι : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {S : Mat (E ⊕ H)} {V : Matrix H E ℂ} {c e : ℝ}

omit [DecidableEq E] [DecidableEq H] in
def blend (S : Mat (E ⊕ H)) (B : Mat E) (A : Mat H) : Mat (E ⊕ H) :=
  S * fromBlocks B 0 0 A * S

omit [DecidableEq E] [DecidableEq H] in
theorem blend_hermitian (hs : S.IsHermitian) {B : Mat E} {A : Mat H}
    (hB : B.IsHermitian) (hA : A.IsHermitian) : (blend S B A).IsHermitian := by
  rw [IsHermitian,blend,conjTranspose_mul,conjTranspose_mul,fromBlocks_conjTranspose,
    hs.eq,hA.eq,hB.eq,conjTranspose_zero,conjTranspose_zero,Matrix.mul_assoc]

theorem blend_mul (hs : S * S = 1) (B B' : Mat E) (A A' : Mat H) :
    blend S (B*B') (A*A') = blend S B A * blend S B' A' := by
  let X := fromBlocks B 0 0 A
  let Y := fromBlocks B' 0 0 A'
  have hXY : fromBlocks (B*B') 0 0 (A*A') = X * Y := by
    unfold X Y
    simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  unfold blend
  rw [hXY]
  change S * (X*Y) * S = S * X * S * (S * Y * S)
  rw [← Matrix.mul_assoc _ (S * Y) S,← Matrix.mul_assoc _ S Y,
    Matrix.mul_assoc (S * X) S S,hs,Matrix.mul_one,Matrix.mul_assoc S X Y]

omit [DecidableEq E] [DecidableEq H] in
theorem blend_add (S : Mat (E ⊕ H)) (B B' : Mat E) (A A' : Mat H) :
    blend S (B+B') (A+A') = blend S B A + blend S B' A' := by
  unfold blend
  rw [← Matrix.add_mul,← Matrix.mul_add,fromBlocks_add,add_zero,add_zero]

omit [DecidableEq E] [DecidableEq H] in
theorem blend_smul (S : Mat (E ⊕ H)) (z : ℂ) (B : Mat E) (A : Mat H) :
    blend S (z • B) (z • A) = z • blend S B A := by
  unfold blend
  rw [← Matrix.smul_mul,← Matrix.mul_smul,fromBlocks_smul,smul_zero,smul_zero]

def factory (hs : S*S = 1) : Mat E × Mat H →+* Mat (E ⊕ H) where
  toFun x := blend S x.1 x.2
  map_zero' := by change blend S 0 0 = 0;rw [blend,fromBlocks_zero,Matrix.mul_zero,Matrix.zero_mul]
  map_one' := by change blend S 1 1 = 1;rw [blend,fromBlocks_one,Matrix.mul_one,hs]
  map_add' x y := blend_add _ _ _ _ _
  map_mul' x y := blend_mul hs _ _ _ _

theorem blend_eval (hs : S*S = 1) (B : ι → Mat E) (A : ι → Mat H) (q : Bracket ι) :
    q.eval (fun i => blend S (B i) (A i)) = blend S (q.eval B) (q.eval A) := by
  induction q with
  | gen _ => rfl
  | comm x y hx hy =>
    rw [Bracket.eval,hx,hy,Bracket.eval,Bracket.eval,← blend_mul hs,← blend_mul hs]
    exact (map_sub (factory hs) (x.eval B * y.eval B,x.eval A * y.eval A)
      (y.eval B * x.eval B,y.eval A * x.eval A)).symm

omit [DecidableEq H] in
theorem blend_low (hS : S.IsHermitian) (h : S * low E H = mix V c e)
    (B : Mat E) (A : Mat H) :
    compress (low E H) (blend S B A) = c^2 • B + e^2 • compress V A := by
  have h' : (low E H)ᴴ * S = (mix V c e)ᴴ := by rw [← h,conjTranspose_mul,hS.eq]
  rw [compress,blend,← Matrix.mul_assoc,← Matrix.mul_assoc,h',Matrix.mul_assoc _ S,
    h,mix,Matrix.mul_assoc,block_stack,stack_gram,conjTranspose_smul,conjTranspose_smul,star_trivial,
    star_trivial,conjTranspose_one,compress]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,smul_smul,
    Matrix.mul_assoc,sq]

#print axioms blend
#print axioms blend_hermitian
#print axioms blend_mul
#print axioms blend_add
#print axioms blend_smul
#print axioms factory
#print axioms blend_eval
#print axioms blend_low
end ADM.Quantum.LieCompress
