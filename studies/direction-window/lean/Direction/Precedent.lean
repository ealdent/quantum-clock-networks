import Direction.Five

-- ClockReturnTwistPhase.lean

/-!
A scalar on the input to the return gate. This is the extra phase used in the clock deduction from a real shift and a balanced two-level reflection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def diagonal (g : X → ℂ) := Matrix.diagonal g

theorem diagonal_unit {g : X → ℂ} (p : ∀ i, Complex.normSq (g i) = 1) :
    BasisChange (diagonal g) := by
  rw [UnitaryAverage.BasisChange,diagonal,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  have e : conj (g i) * g i = 1 := by simpa using LastWindow.cancel (p i) 1
  by_cases h : i=j
  · subst j
    simp [e]
  simp [h]

theorem diagonal_action (g : X → ℂ) (i : X) :
    diagonal g *ᵥ ket i = g i • ket i := by
  funext j
  by_cases h : i=j
  · subst j
    simp [diagonal,Matrix.mulVec,dotProduct,ket]
  simp [diagonal,Matrix.mulVec,dotProduct,ket,Ne.symm h]

def angle (n : ℕ) (q : ℂ) : Space n → ℂ
  | none => 1
  | some i => q^i.val

def atLast (n : ℕ) (w : ℂ) : Space n → ℂ
  | none => 1
  | some i => if i.val = n then w else 1

def twisted (n : ℕ) (a b : ℝ) (w : ℂ) := step n a b (-1) * diagonal (atLast n w)

theorem valid (n : ℕ) (h : a^2+b^2=1) (p : Complex.normSq w=1) :
    BasisChange (twisted n a b w) := by
  apply UnitaryAverage.compose (LateSign.valid _ h (by simp))
  apply diagonal_unit
  rintro (_|i)
  · exact map_one _
  simp only [atLast]
  split <;> simp [p]

theorem angles (n : ℕ) (p : Complex.normSq q=1) :
    BasisChange (diagonal (angle n q)) := by
  apply diagonal_unit
  rintro (_|i)
  · exact map_one _
  simp [angle,p]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistGauge.lean

/-!
Rephasing the numbered modes moves the phase on the last input into the extra mode. The start vector is fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def endMode (n : ℕ) := ket (some (Fin.last n))

theorem last_step (n : ℕ) (a b : ℝ) (z : ℂ) :
    step n a b z *ᵥ endMode n = (a:ℂ) • start n + (b:ℂ) • extra n := by
  have l : endMode n = LateSign.orbit n a b z n :=
    (LateSign.early a b z le_rfl).symm
  rw [l,← LateSign.wrap]
  exact (SignWindow.next _ _ _).symm

theorem begins (n : ℕ) (q : ℂ) :
    diagonal (angle n q) *ᵥ start n = start n := by
  rw [LateSign.start,diagonal_action]
  simp [angle,LateSign.head]

theorem additional (n : ℕ) (q : ℂ) :
    diagonal (angle n q) *ᵥ extra n = extra n := by
  rw [LateSign.extra,diagonal_action,angle,one_smul]

theorem turn (a b : ℝ) (k : q^(n+1)*w=1) :
    diagonal (angle n q) * step n a b (-q) =
      q • (twisted n a b w * diagonal (angle n q)) := by
  apply LastForm.ket_ext
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,twisted]
  cases j with
  | none =>
    change _ *ᵥ (_ *ᵥ extra n) = q • (_ *ᵥ (_ *ᵥ extra n))
    rw [additional,LateSign.exit_step,Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,
      Matrix.mulVec_smul,begins,additional,← Matrix.mulVec_mulVec,LateSign.extra,diagonal_action,
      atLast,one_smul,← LateSign.extra,LateSign.exit_step,smul_smul,mul_neg_one]
  | some j =>
    rcases j with ⟨j,h⟩
    rw [diagonal_action,Matrix.mulVec_smul,← Matrix.mulVec_mulVec,diagonal_action,
      Matrix.mulVec_smul,angle,atLast]
    by_cases r : j=n
    · subst j
      rw [if_pos rfl]
      change _ *ᵥ (_ *ᵥ endMode n) = q • q^n • w • (_ *ᵥ endMode n)
      rw [last_step,last_step,Matrix.mulVec_add,Matrix.mulVec_smul,
        Matrix.mulVec_smul,begins,additional,smul_smul,smul_smul,← pow_succ',k,one_smul]
    rw [if_neg r,one_smul,LateSign.shift a b (-q) (show j < n by omega),
      LateSign.shift a b (-1) (show j < n by omega),diagonal_action,angle,smul_smul,pow_succ']

local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem gauge (a b : ℝ) (p : Complex.normSq q=1) (h : q^(n+1)*w=1) :
    Equivalent (step n a b (-q)) (start n) (twisted n a b w) (start n) := by
  have u := angles n p
  refine ⟨_,_,u,?_,p,begins n q,turn a b h⟩
  exact Matrix.mul_eq_one_comm.mp u

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistCircle.lean

/-!
The input phase itself parameterizes the endpoint circle, with no root in the final formula. Real inputs give zero signal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

open LastSignal (axis radius)

def path (n : ℕ) (a b : ℝ) (w : ℂ) :=
  SignWindow.run (twisted n a b w) (start n)

theorem root (n : ℕ) (u : Complex.normSq w = 1) :
    ∃ q : ℂ, Complex.normSq q = 1 ∧ q^(n+1) * w = 1 := by
  have p : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at u
    nlinarith [norm_nonneg w]
  obtain ⟨q,h,e⟩ := LastWindow.turn_real w (show 0 < n+1 by omega)
  rw [p,Complex.ofReal_one] at e
  exact ⟨q,h,e⟩

theorem zeros (n : ℕ) (a b : ℝ) (u : Complex.normSq w = 1) :
    Gap (path n a b w) (n+1) := by
  obtain ⟨_,h,e⟩ := root n u
  exact ((gauge a b h e).gap (n+1)).mp (fun i p r => LateSign.quiet _ _ _ p (by omega))

theorem angle_value (p : Complex.normSq q = 1) (h : q^(n+1) * w = 1) :
    (-1:ℂ)^n * conj ((-q)^(n+1)) = -w := by
  have r : conj (q^(n+1)) = w := by
    calc
      _ = conj (q^(n+1)) * (q^(n+1) * w) := by rw [h,mul_one]
      _ = _ := by rw [← mul_assoc,LastWindow.cancel p,one_mul]
  rw [neg_eq_neg_one_mul q,mul_pow,map_mul,r,map_pow,map_neg,map_one,
    ← mul_assoc,← pow_add,show n+(n+1)=2*n+1 by omega,pow_succ,pow_mul]
  simp

theorem circle (n : ℕ) (h : a^2+b^2=1) (u : Complex.normSq w = 1) :
    triangle (path n a b w) (n+1) (n+1) =
      axis a - (radius (n+2) a : ℂ) * w := by
  obtain ⟨q,p,e⟩ := root n u
  rw [path,← (gauge a b p e).product,← LateSign.orbit,LastSignal.splitter n h,
    angle_value p e,mul_neg,sub_eq_add_neg]

theorem signal (n : ℕ) (h : a^2+b^2=1) (u : Complex.normSq w = 1) :
    (triangle (path n a b w) (n+1) (n+1)).im = -radius (n+2) a * w.im := by
  rw [circle n h u,Complex.sub_im,LastSignal.center_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,zero_sub,neg_mul]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistWindow.lean

/-!
An input phase i on the last numbered mode converts the real gate into a latest-detection example. The phase-free gate alone has no detectable sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem untwisted (n : ℕ) (a b : ℝ) : twisted n a b 1 = step n a b (-1) := by
  have h : atLast n 1 = fun _ => 1 := by
    funext i
    cases i <;> simp [atLast]
  rw [twisted,h]
  have k : ∀ {Y : Type} [Fintype Y], diagonal (fun _ : Y => (1:ℂ)) = 1 := by
    intros
    ext i j
    rw [Matrix.one_apply]
    by_cases z : i=j <;> simp [diagonal,z]
  rw [k]
  exact Matrix.mul_one _

theorem real_hidden (n : ℕ) (h : a^2+b^2=1) :
    RayFrame.Same (LateSign.orbit n a b (-1))
      (SignWindow.run (step n a b (-1))ᴴ (start n)) := by
  have p : Complex.normSq (1:ℂ)=1 := map_one _
  have u := valid n h p
  have q := (LastWindow.dichotomy (SignWindow.clock u (LateSign.ready _))
    (opposite u (LateSign.ready _)) (SignWindow.mirror u (LateSign.ready _))
    (LateSign.size n).le (by omega) (zeros n a b p)).mpr
    (by rw [← path,signal n h p,Complex.one_im,mul_zero])
  rw [untwisted] at q
  exact q

theorem delayed (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) (r : 0 < b)
    (k : Complex.normSq w = 1) :
    (∀ m, Direction (twisted n a b w) (start n) m ↔ 2*(n+2)-1 ≤ m) ↔ w.im ≠ 0 := by
  rw [LastWindow.threshold (valid n h k) (LateSign.ready _) (LateSign.size n) (by omega)]
  change Witness (path n a b w) (n+1) ↔ _
  rw [Witness,and_iff_right (zeros n a b k),signal n h k,LastSignal.radius,
    show 1-a^2=b^2 by linarith,mul_ne_zero_iff,neg_ne_zero,and_iff_right (by positivity)]

theorem quarter_turn (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) (r : 0 < b) :
    (∀ m, Direction (twisted n a b Complex.I) (start n) m ↔ 2*(n+2)-1 ≤ m) ∧
    (triangle (path n a b Complex.I) (n+1) (n+1)).im = -(b^2*a^(n+2)) := by
  have e : Complex.normSq Complex.I = 1 := by simp
  refine ⟨(delayed n h p r e).mpr (by simp),?_⟩
  rw [signal n h e,Complex.I_im,mul_one,LastSignal.radius,show 1-a^2=b^2 by linarith]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistCoordinates.lean

/-!
Reorder the ordinary d coordinates as d−1 down to 1 and negate coordinate 0. In this basis the backwards shift followed on its input by a Hadamard has the real splitter form.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

abbrev Index (n : ℕ) := Fin (n+2)

def high (n : ℕ) : Index n := Fin.last (n+1)
def descending (n : ℕ) (i : Fin (n+1)) : Index n := ⟨n+1-i.val,by omega⟩

def vector (n : ℕ) : Space n → Index n → ℂ
  | none => -ket 0
  | some j => ket (descending n j)

def change (n : ℕ) : Matrix (Index n) (Space n) ℂ := fun i j => vector n j i

theorem bottom (n : ℕ) : descending n (Fin.last n) = 1 := by
  ext
  simp [descending]

theorem top (n : ℕ) : descending n 0 = high n := by
  ext
  simp [descending,high]

theorem positive (n : ℕ) (j : Fin (n+1)) : descending n j ≠ 0 := by
  rw [Ne,Fin.ext_iff,descending,Fin.val_zero]
  dsimp
  omega

theorem inj (n : ℕ) : Function.Injective (descending n) := by
  intro i j p
  rw [Fin.ext_iff,descending,descending] at p
  dsimp only at p
  exact Fin.ext (by omega)

theorem value (n : ℕ) (i : Space n) : change n *ᵥ ket i = vector n i := by
  funext j
  simp [Matrix.mulVec,dotProduct,ket,change]

theorem pointed (n : ℕ) : change n *ᵥ start n = ket (high n) := by
  rw [LateSign.start,LateSign.head,value,vector,top]

theorem zero (n : ℕ) : change n *ᵥ extra n = -ket 0 :=
  value n none

theorem last (n : ℕ) : change n *ᵥ endMode n = ket 1 := by
  rw [endMode,value,vector,bottom]

theorem finish {Y : Type} [Fintype Y] {B : Matrix Y X ℂ}
    (e : Fintype.card X = Fintype.card Y) (h : FrameShell.Iso B) : B * Bᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq e)).mp h

local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem orthonormal (n : ℕ) : FrameShell.Iso (change n) := by
  ext i j
  rw [Matrix.one_apply]
  change dot (vector n i) (vector n j) = _
  have r : vector n none = (-1:ℂ) • ket 0 := by rw [vector,neg_one_smul]
  cases i with
  | none =>
    cases j with
    | none => rw [r,dot_scale_l,dot_scale_r,LateSign.basis,if_pos rfl,if_pos rfl];simp
    | some j =>
      rw [r,vector,dot_scale_l,LateSign.basis,if_neg (positive n j).symm,if_neg (by simp),mul_zero]
  | some i =>
    cases j with
    | none =>
      rw [r,vector,dot_scale_r,LateSign.basis,if_neg (positive n i),if_neg (by simp),mul_zero]
    | some j =>
      rw [vector,vector,LateSign.basis]
      by_cases h : i=j
      · subst j;rw [if_pos rfl,if_pos rfl]
      rw [if_neg (fun e => h (inj n e)),if_neg (by simpa using h)]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistHadamard.lean

/-!
Matrix action of W = S† H₀₁ on the numbered basis. The balanced block uses positive amplitude 1/√2. The input phase acts only at original coordinate 1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def back (n : ℕ) := UnitaryAverage.relabel (finRotate (n+2))
def block (n : ℕ) (a : ℝ) := LateSign.gate (X:=Index n) 0 1 a a 1
def realStep (n : ℕ) (a : ℝ) := back n * block n a
def mark (n : ℕ) (w : ℂ) (i : Index n) := if i=1 then w else 1
def phased (n : ℕ) (a : ℝ) (w : ℂ) := realStep n a * diagonal (mark n w)

theorem backward (n : ℕ) (i : Index n) :
    back n *ᵥ ket i = ket ((finRotate (n+2)).symm i) :=
  LateSign.rotate (finRotate (n+2)).symm _

theorem wrap (n : ℕ) : back n *ᵥ ket 0 = ket (high n) := by
  rw [backward,show (finRotate (n+2)).symm 0 = high n from
    (Equiv.symm_apply_eq ..).mpr finRotate_last.symm]

theorem low (n : ℕ) : back n *ᵥ ket 1 = ket 0 := by
  rw [backward,show (finRotate (n+2)).symm 1 = 0 from (Equiv.symm_apply_eq ..).mpr (by simp)]

theorem outside (p : i < n) : descending n ⟨i,by omega⟩ ≠ 1 := by
  simp only [Ne,Fin.ext_iff,descending,Fin.val_one]
  omega

theorem advances (a : ℝ) (p : i < n) :
    realStep n a *ᵥ ket (descending n ⟨i,by omega⟩) = ket (descending n ⟨i+1,by omega⟩) := by
  rw [realStep,← Matrix.mulVec_mulVec,block,LateSign.column,LateSign.mode,
    if_neg (positive _ _),if_neg (outside p),backward]
  congr 1
  rw [Equiv.symm_apply_eq]
  have h : n+1-(i+1) < n+1 := by omega
  rw [descending,descending,finRotate_of_lt h]
  exact Fin.ext (by dsimp only;omega)

theorem return_one (n : ℕ) (a : ℝ) :
    realStep n a *ᵥ ket 1 = (a:ℂ) • ket (high n) - (a:ℂ) • ket 0 := by
  rw [realStep,← Matrix.mulVec_mulVec,block,LateSign.column,LateSign.mode,
    if_neg (by simp),if_pos rfl,one_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_smul,wrap,low]

theorem return_zero (n : ℕ) (a : ℝ) :
    realStep n a *ᵥ ket 0 = (a:ℂ) • ket (high n) + (a:ℂ) • ket 0 := by
  rw [realStep,← Matrix.mulVec_mulVec,block,LateSign.column,LateSign.mode,if_pos rfl,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,wrap,low]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistIdentification.lean

/-!
Identify the real and phase-modified gates in ordinary coordinates with the abstract splitter by one signed permutation matrix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

theorem real_map (n : ℕ) (a : ℝ) :
    change n * step n a a (-1) = realStep n a * change n := by
  apply LastForm.ket_ext
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  cases j with
  | none =>
    change _ *ᵥ (_ *ᵥ extra n) = _ *ᵥ (_ *ᵥ extra n)
    rw [LateSign.exit_step,Matrix.mulVec_smul,Matrix.mulVec_sub,
      Matrix.mulVec_smul,Matrix.mulVec_smul,pointed,zero,Matrix.mulVec_neg,return_zero]
    module
  | some i =>
    rcases i with ⟨i,p⟩
    by_cases k : i=n
    · subst i
      change _ *ᵥ (_ *ᵥ endMode n) = _ *ᵥ (_ *ᵥ endMode n)
      rw [last_step,last,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        pointed,zero,return_one,smul_neg,sub_eq_add_neg]
    rw [LateSign.shift a a (-1) (show i < n by omega),value,value,vector,vector,
      advances _ (by omega)]

theorem mark_map (n : ℕ) (w : ℂ) :
    change n * diagonal (atLast n w) = diagonal (mark n w) * change n := by
  apply LastForm.ket_ext
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,diagonal_action,
    Matrix.mulVec_smul,value]
  cases j with
  | none =>
    rw [vector,atLast,one_smul,Matrix.mulVec_neg,diagonal_action,mark,
      if_neg (by simp),one_smul]
  | some i =>
    rcases i with ⟨i,p⟩
    rw [vector,atLast,diagonal_action,mark]
    by_cases e : i=n
    · subst i
      rw [if_pos rfl,show descending n ⟨n,p⟩ = 1 from bottom n,if_pos rfl]
    rw [if_neg e,if_neg (outside (by omega))]

local instance (priority := 2000) (n : ℕ) : DecidableEq (Index n) :=
  fun i j => Classical.propDecidable (i=j)

theorem identification (n : ℕ) (a : ℝ) (w : ℂ) :
    Carries (twisted n a a w) (start n) (phased n a w) (ket (high n)) (change n) 1 := by
  refine ⟨orthonormal n,finish ?_ (orthonormal n),map_one _,pointed n,?_⟩
  · rw [LateSign.size,Fintype.card_fin]
  rw [twisted,phased,one_smul,← Matrix.mul_assoc,real_map,Matrix.mul_assoc,mark_map,
    Matrix.mul_assoc]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistOriginal.lean

/-!
Move from H₀₁S† to S†H₀₁, keeping the actual start ket. At d=2 the Hadamard moves the initial ket, so a separate diagonal sign is necessary for this identification.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def balanced := 1 / Real.sqrt 2
def original (n : ℕ) := block n balanced * back n

theorem balance : 0 < balanced ∧ balanced^2 + balanced^2 = 1 := by
  unfold balanced
  constructor
  · positivity
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem block_unit (n : ℕ) : BasisChange (block n balanced) :=
  LateSign.unitary_gate (by simp) balance.2 (map_one _)

theorem back_unit (n : ℕ) : BasisChange (back n) :=
  UnitaryAverage.permutation (finRotate (n+2)).injective

theorem original_unit (n : ℕ) : BasisChange (original n) :=
  UnitaryAverage.compose (block_unit n) (back_unit n)

theorem phased_unit (n : ℕ) (h : Complex.normSq w = 1) : BasisChange (phased n balanced w) := by
  apply UnitaryAverage.compose (UnitaryAverage.compose (back_unit n) (block_unit n))
  apply diagonal_unit
  intro i
  rw [mark]
  split <;> simp [h]

theorem block_square (n : ℕ) : block n balanced * block n balanced = UnitaryAverage.eye (Index n) := by
  have u := block_unit n
  have h : (block n balanced)ᴴ = block n balanced := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    simp only [block,LateSign.gate,LateSign.mode]
    split_ifs <;> subst_vars <;>
      simp_all [LateSign.ket,@eq_comm (Index n)]
  rw [UnitaryAverage.BasisChange,h] at u
  exact u

theorem axis_fixed (p : 0 < n) : block n balanced *ᵥ ket (high n) = ket (high n) := by
  have h : high n ≠ 1 := by simp [high,Fin.ext_iff];omega
  have j : high n ≠ 0 := by simp [high,Fin.ext_iff]
  rw [block,LateSign.column,LateSign.mode,if_neg j,if_neg h]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistStart.lean

/-!
The pointed-coordinate comparison, including d = 2. It concerns the orbit in the multiplicative-domain calculation. The channel index is a different theorem.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def sign (i : Index 0) : ℂ := if i = 0 then -1 else 1

theorem rows (g : X → ℂ) (A : Mat X) (i j : X) :
    (diagonal g * A) i j = g i * A i j := by rw [diagonal,Matrix.diagonal_mul]

theorem cols (g : X → ℂ) (A : Mat X) (i j : X) :
    (A * diagonal g) i j = A i j * g j := by rw [diagonal,Matrix.mul_diagonal]

theorem binary_map :
    diagonal sign * original 0 = realStep 0 balanced * diagonal sign := by
  ext i j
  rw [rows,cols,original,realStep,
    Matrix.mul_apply,Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Index,Fin.sum_univ_two,sign,block,LateSign.gate,LateSign.mode,LateSign.ket,back,
      UnitaryAverage.relabel,show finRotate 2 0 = 1 by decide,show finRotate 2 1 = 0 by decide]

local instance (priority := 2000) (n : ℕ) : DecidableEq (Index n) :=
  fun i j => Classical.propDecidable (i=j)

theorem comparison (n : ℕ) :
    Equivalent (original n) (ket (high n)) (realStep n balanced) (ket (high n)) := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · have u : BasisChange (diagonal sign) := by
      apply diagonal_unit
      intro i
      rw [sign]
      split <;> simp
    refine ⟨_,_,u,finish rfl u,map_one _,?_,?_⟩
    · rw [diagonal_action,sign,if_neg (by simp [high]),one_smul]
    rw [one_smul,binary_map]
  have h := block_unit n
  refine ⟨_,_,h,finish rfl h,map_one _,axis_fixed p,?_⟩
  have q : block n balanced * block n balanced = 1 := block_square n
  rw [original,realStep,one_smul,← mul_assoc,q,one_mul,mul_assoc,q,mul_one]

end ClockNetwork.ReturnTwist
end

-- ClockReturnTwistResult.lean

/-!
The real predecessor cannot distinguish the sign. The marked-coordinate phase gives the sharp integer span, with an explicit signed triangle at the original labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

theorem ready (n : ℕ) : dot (ket (high n)) (ket (high n)) = 1 := by
  rw [LateSign.basis,if_pos rfl]

theorem erase (n : ℕ) : phased n balanced 1 = realStep n balanced := by
  have h : mark n 1 = fun _ => 1 := by funext i; simp [mark]
  have k : ∀ {Y : Type} [Fintype Y] (M : Mat Y), M * diagonal (fun _ : Y => (1:ℂ)) = M := by
    intro Y _ M
    ext i j
    rw [cols,mul_one]
  rw [phased,h,k]

theorem predecessor (n : ℕ) :
    Equivalent (step n balanced balanced (-1)) (start n) (original n) (ket (high n)) := by
  have r : Equivalent (twisted n balanced balanced 1) (start n) (phased n balanced 1)
      (ket (high n)) := ⟨_,_,identification n balanced 1⟩
  rw [untwisted,erase] at r
  exact r.trans (comparison n).flip

theorem blind (n : ℕ) :
    RayFrame.Same (SignWindow.run (original n) (ket (high n)))
      (SignWindow.run (original n)ᴴ (ket (high n))) := by
  have h := original_unit n
  have u := ready n
  have g : Gap (LateSign.orbit n balanced balanced (-1)) (n+1) :=
    fun i p q => LateSign.quiet _ _ _ p (by omega)
  have v := LateSign.valid n balance.2 (by simp : Complex.normSq (-1) = 1)
  have e := (LastWindow.dichotomy (SignWindow.clock v (LateSign.ready n))
    (opposite v (LateSign.ready n)) (SignWindow.mirror v (LateSign.ready n))
    (LateSign.size n).le (by omega) g).mp (real_hidden n balance.2)
  apply (LastWindow.dichotomy (SignWindow.clock h u) (opposite h u) (SignWindow.mirror h u)
    (t:=n+1) (by simp [Index]) (by omega) (((predecessor n).gap _).mp g)).mpr
  rwa [← (predecessor n).product]

theorem example_clock (n : ℕ) :
    let V := phased n balanced Complex.I
    let v := ket (high n)
    BasisChange V ∧ dot v v = 1 ∧ (∀ m, Direction V v m ↔ 2*(n+2)-1 ≤ m) ∧
      (triangle (SignWindow.run V v) (n+1) (n+1)).im = -(balanced^(n+4)) := by
  have h := phased_unit n (by simp : Complex.normSq Complex.I = 1)
  have e := ready n
  have k : Equivalent (twisted n balanced balanced Complex.I) (start n)
      (phased n balanced Complex.I) (ket (high n)) := ⟨_,_,identification n _ _⟩
  have l := valid n balance.2 (by simp : Complex.normSq Complex.I = 1)
  obtain ⟨m,t⟩ := quarter_turn n balance.2 balance.1 balance.1
  have y := (LastWindow.threshold l (LateSign.ready n) (LateSign.size n) (by omega)).mp m
  refine ⟨h,e,(LastWindow.threshold h e (d:=n+2) (by simp) (by omega)).mpr
    ((k.witness _).mp y),?_⟩
  rw [← k.product,← path,t,← pow_add,show 2+(n+2)=n+4 by omega]

end ClockNetwork.ReturnTwist
end
