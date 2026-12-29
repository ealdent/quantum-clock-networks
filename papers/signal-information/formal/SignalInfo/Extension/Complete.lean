import SignalInfo.Extension.PathThree

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def uniform (n : ℕ) (_ : Fin n) : ℝ := 1 / n

variable [NeZero n]

theorem cardPos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

theorem uniformPos (i : Fin n) : 0 < uniform n i := by
  exact div_pos one_pos cardPos

theorem uniformSum : ∑ i, uniform n i = 1 := by
  have h : (n:ℝ) ≠ 0 := cardPos.ne'
  simp [uniform,h]

def flatProj (n : ℕ) : RMat (Fin n) := Matrix.of fun _ _ => 1/(n:ℝ)
def completeGram (n : ℕ) (b : ℝ) : RMat (Fin n) :=
  ((1-b)/n) • (1 : RMat (Fin n)) + b • flatProj n

theorem flatIdem : flatProj n * flatProj n = flatProj n := by
  have h : (n:ℝ) ≠ 0 := cardPos.ne'
  ext i j
  simp [flatProj,Matrix.mul_apply]
  field_simp

theorem flatPSD : (flatProj n).PosSemidef := by
  have s : (flatProj n)ᴴ = flatProj n := by ext; simp [flatProj]
  simpa only [s,flatIdem] using posSemidef_conjTranspose_mul_self (flatProj n)

variable {b : ℝ}

theorem completePD (l : 0 < b) (u : b < 1) :
    (completeGram n b).PosDef :=
  (Matrix.PosDef.one.smul (div_pos (sub_pos.mpr u) cardPos)).add_posSemidef
    (flatPSD.smul l.le)

theorem completeEntries (i j : Fin n) :
    completeGram n b i j = if i = j then uniform n i else b/n := by
  have h : (n:ℝ) ≠ 0 := cardPos.ne'
  by_cases e : i = j <;> simp [completeGram,flatProj,uniform,e] <;> field_simp
  ring

theorem completeFeasible (l : 0 < b) (u : b < 1) :
    completeGram n b ∈ Feasible (uniform n) (fun _ _ => b) := by
  refine ⟨(completePD l u).posSemidef,fun i => by rw [completeEntries,if_pos rfl],?_⟩
  intro i j ne
  rw [completeEntries,if_neg ne,uniform,uniform,Real.sqrt_mul_self (by positivity)]
  exact le_of_eq (by ring)

theorem completeRoots (l : 0 < b) (u : b < 1) (i : Fin n) :
    let a := (1-b)/n
    let x := (completePD (n := n) l u).isHermitian.eigenvalues i
    x = a ∨ x = a+b := by
  intro a x
  let h := (completePD (n := n) l u).isHermitian
  let v := (h.eigenvectorBasis i).ofLp
  have ne : v ≠ 0 := by
    intro z
    exact h.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun z j)
  have k : (completeGram n b - a • (1 : RMat (Fin n))) *ᵥ v = (x-a) • v := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_smul]
    exact congrArg (· - a • v) (h.mulVec_eigenvectorBasis i)
  rw [show completeGram n b - a • (1 : RMat (Fin n)) = b • flatProj n from
    add_sub_cancel_left _ _,Matrix.smul_mulVec] at k
  have z : (x-a) • (flatProj n *ᵥ v) = (x-a) • v := by
    rw [← mulVec_smul,← k,mulVec_smul,mulVec_mulVec,flatIdem,k]
  have e : ((x-a)*(x-a)) • v = (b*(x-a)) • v := by
    rw [MulAction.mul_smul,← k,smul_comm (x-a),z,MulAction.mul_smul]
  have f : (x-a)*(x-a) = b*(x-a) := smul_left_injective ℝ ne e
  have t : (x-a)*(x-(a+b)) = 0 := by linarith
  exact (mul_eq_zero.mp t).imp sub_eq_zero.mp sub_eq_zero.mp

end SignalRead.Extension
