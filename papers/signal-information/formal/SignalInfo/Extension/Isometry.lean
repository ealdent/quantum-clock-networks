import SignalInfo.Extension.Tensor

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Equal Grams yield a common isometry into the larger ambient space. -/
theorem gramIsometry (J : Matrix F E ℂ) (j : Jᴴ * J = 1)
    (A : Matrix E F ℂ) (B : CMat F) (g : Aᴴ * A = Bᴴ * B) :
    ∃ V : Matrix F E ℂ, Vᴴ * V = 1 ∧ V * A = B := by
  obtain ⟨U,u⟩ := unitaryPolar (J * A)
  obtain ⟨W,w⟩ := unitaryPolar B
  have e : (J * A)ᴴ * (J * A) = Bᴴ * B := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,j,Matrix.mul_one,g]
  rw [e] at u
  refine ⟨W.val * U.valᴴ * J,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ W.valᴴ W.val,left,Matrix.mul_one,
      Matrix.mul_assoc _ U.val U.valᴴ,right,Matrix.mul_one,j]
  · rw [Matrix.mul_assoc,u,← Matrix.mul_assoc,Matrix.mul_assoc W.val,left,Matrix.mul_one,← w]

theorem rangeFixed {V B : Matrix F E ℂ} (v : Vᴴ * V = 1)
    {A : CMat E} (h : V * A * Vᴴ = B * Bᴴ) : V * Vᴴ * B = B := by
  let P := 1 - V * Vᴴ
  have e : P * V = 0 := by
    unfold P
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,v,Matrix.mul_one,sub_self]
  have f : (P * B)ᴴᴴ * (P * B)ᴴ = 0 := by
    rw [conjTranspose_conjTranspose,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc P B,
      ← h,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  have t := congrArg Matrix.conjTranspose (conjTranspose_mul_self_eq_zero.mp f)
  rw [conjTranspose_conjTranspose,conjTranspose_zero] at t
  unfold P at t
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at t
  exact t.symm

variable {p : Fin n → ℝ} {G : RMat (Fin n)} {x : Vectors n n} {R : Ensemble n E}

theorem copiesIffTensor [NeZero n] (hp : ∀ i, 0 < p i) (g : gram p x = toComplex G) :
    Copies R p G ↔ TensorForm R G x := by
  constructor
  · rintro ⟨A,q,f,pos,mass,same,t⟩
    let B := tensorColumns x q
    let L : Matrix E (Fin n × E) ℂ := Matrix.of fun a z => A z.1 a z.2
    let H : CMat (Fin n × E) := Matrix.of fun z w => B w.1 z w.2
    have e (i j) : (A i)ᴴ * A j = (B i)ᴴ * B j :=
      smul_right_injective (CMat E) (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
        ((t i j).trans (tensorGram hp g pos same i j).symm)
    have s : Lᴴ * L = Hᴴ * H := by
      ext ⟨i,a⟩ ⟨j,b⟩
      exact congrArg (fun M => M a b) (e i j)
    obtain ⟨V,v,w⟩ := gramIsometry (J (0 : Fin n)) (isometry _) L H s
    have r (i : Fin n) : V * A i = B i := by
      ext z a
      exact congrArg (fun M => M z (i,a)) w
    refine ⟨V,q,v,pos,mass,same,?_⟩
    intro i
    rw [← f,← tensorState x pos,← Matrix.mul_assoc,Matrix.mul_assoc _ (A i)ᴴ,
      ← conjTranspose_mul,r]
  · rintro ⟨V,q,v,pos,mass,same,t⟩
    let B := tensorColumns x q
    have h i : V * R.state i * Vᴴ = B i * (B i)ᴴ :=
      (t i).trans (tensorState x pos i).symm
    refine ⟨fun i => Vᴴ * B i,q,?_,pos,mass,same,?_⟩
    · intro i
      rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,
        ← h,← Matrix.mul_assoc,← Matrix.mul_assoc,v,Matrix.one_mul,Matrix.mul_assoc,v,Matrix.mul_one]
    intro i j
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ V Vᴴ,Matrix.mul_assoc,rangeFixed v (h j)]
    exact tensorGram hp g pos same i j

end SignalRead.Extension
