import Direction.Transfer

-- ClockLastFormRelation.lean

/-!
Two pointed unitaries have the same form when one unitary identifies their starts and intertwines the steps up to a scalar of unit modulus.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

structure Carries (U : Mat X) (x : X → ℂ) (V : Mat Y) (v : Y → ℂ)
    (B : Matrix Y X ℂ) (w : ℂ) : Prop where
  iso : Iso B
  onto : B * Bᴴ = 1
  unit : Complex.normSq w = 1
  first : B *ᵥ x = v
  intertwine : B * U = w • (V * B)

def Equivalent (U : Mat X) (x : X → ℂ) (V : Mat Y) (v : Y → ℂ) :=
  ∃ B w, Carries U x V v B w

variable {B : Matrix Y X ℂ} {D : Matrix Z Y ℂ} {u : Z → ℂ}

theorem Carries.reverse (c : Carries U x V v B w) :
    Carries V v U x Bᴴ (conj w) := by
  have e : Bᴴ * B = 1 := c.iso
  have p : conj w*w = 1 := by simpa only [pow_one] using LastWindow.cancel c.unit 1
  refine ⟨by rw [Iso,Matrix.conjTranspose_conjTranspose,c.onto],
    by rw [Matrix.conjTranspose_conjTranspose,e],by rw [Complex.normSq_conj,c.unit],?_,?_⟩
  · rw [← c.first,Matrix.mulVec_mulVec,e,Matrix.one_mulVec]
  have h := congrArg (fun A => Bᴴ * A * Bᴴ) c.intertwine
  dsimp only at h
  rw [← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,c.onto,Matrix.mul_one] at h
  rw [h,smul_smul,p,one_smul]

theorem Carries.compose (c : Carries U x V v B w) (r : Carries V v W u D q) :
    Carries U x W u (D*B) (w*q) := by
  have e : Bᴴ * B = 1 := c.iso
  have l : Dᴴ * D = 1 := r.iso
  refine ⟨?_,?_,by rw [map_mul,c.unit,r.unit,one_mul],
    by rw [← Matrix.mulVec_mulVec,c.first,r.first],?_⟩
  · rw [Iso,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,
      l,Matrix.one_mul,e]
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D B,
      c.onto,Matrix.mul_one,r.onto]
  · rw [Matrix.mul_assoc,c.intertwine,Matrix.mul_smul,← Matrix.mul_assoc,r.intertwine,
      Matrix.smul_mul,Matrix.mul_assoc,smul_smul]

theorem Equivalent.flip (c : Equivalent U x V v) : Equivalent V v U x := by
  obtain ⟨_,_,r⟩ := c
  exact ⟨_,_,r.reverse⟩

theorem Equivalent.trans (c : Equivalent U x V v) (r : Equivalent V v W u) :
    Equivalent U x W u := by
  obtain ⟨_,_,i⟩ := c
  obtain ⟨_,_,j⟩ := r
  exact ⟨_,_,i.compose j⟩

end ClockNetwork.LastForm
end

-- ClockLastFormInvariants.lean

/-!
The return modulus and oriented triangle are unchanged by unitary identification and a global step phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}
variable {B : Matrix Y X ℂ} {D : Matrix Z Y ℂ} {u : Z → ℂ}

theorem Carries.all (c : Carries U x V v B w) (i : ℕ) :
    B *ᵥ SignWindow.run U x i = w^i • SignWindow.run V v i := by
  induction i with
  | zero => rw [SignWindow.zero,SignWindow.zero,c.first,pow_zero,one_smul]
  | succ i ih =>
    rw [SignWindow.next,Matrix.mulVec_mulVec,c.intertwine,Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,smul_smul,← pow_succ',SignWindow.next]

theorem Carries.returns (c : Carries U x V v B w) (i : ℕ) :
    lag (SignWindow.run U x) i = lag (adjust w (SignWindow.run V v)) i := by
  rw [SignWindow.lag,← ShellSign.inner c.iso,c.all,c.all]
  rfl

def data (U : Mat X) (x : X → ℂ) (t : ℕ) :=
  (‖lag (SignWindow.run U x) t‖,triangle (SignWindow.run U x) t t)

theorem Equivalent.invariant (e : Equivalent U x V v) (t : ℕ) :
    data U x t = data V v t := by
  obtain ⟨B,w,c⟩ := e
  have h : ‖w‖ = 1 := by
    have r := c.unit
    rw [Complex.normSq_eq_norm_sq] at r
    nlinarith [norm_nonneg w]
  unfold data
  refine Prod.ext ?_ ?_
  · change ‖lag (SignWindow.run U x) t‖ = ‖lag (SignWindow.run V v) t‖
    rw [c.returns,LastWindow.shifted,norm_mul,norm_pow,h,one_pow,one_mul]
  change triangle (SignWindow.run U x) t t = triangle (SignWindow.run V v) t t
  rw [← LastWindow.unchanged c.unit (SignWindow.run V v)]
  simp only [triangle,c.returns]

end ClockNetwork.LastForm
end

-- ClockLastFormResidual.lean

/-!
Normalize the part of the first return orthogonal to the initial run. The extra mode is occupied whenever the endpoint product is nonreal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

def residual (f : ℕ → X → ℂ) (t : ℕ) (a b : ℝ) :=
  (b:ℂ)⁻¹ • (f t - (a:ℂ) • f 0)

theorem interior (c : Coordinates f n w a b z) (e : (triangle f (n+1) (n+1)).im ≠ 0) :
    0 < a ∧ 0 < b ∧ 0 < LastSignal.radius (n+2) a := by
  have p : 0 < LastSignal.radius (n+2) a := (abs_pos.mpr e).trans_le (LastSignal.envelope c)
  have h := c.nonneg
  have k := c.law.leak
  refine ⟨?_,?_,p⟩
  · rcases h.eq_or_lt with l|l
    · rw [LastSignal.radius,← l,zero_pow (by omega : n+2 ≠ 0),mul_zero] at p
      exact (lt_irrefl _ p).elim
    exact l
  rcases k.eq_or_lt with l|l
  · rw [LastSignal.radius,show 1-a^2=b^2 by linarith [c.law.norm],← l] at p
    norm_num at p
  exact l

omit [Fintype X] in
theorem expand (f : ℕ → X → ℂ) (t : ℕ) (a : ℝ) (p : 0 < b) :
    (a:ℂ) • f 0 + (b:ℂ) • residual f t a b = f t := by
  rw [residual,smul_smul,mul_inv_cancel₀ (by exact_mod_cast p.ne'),one_smul,add_sub_cancel]

theorem orthogonal (u : Orbit f) (c : Split f t a b z) (h : i < t) :
    dot (f i) (residual f t a b) = 0 := by
  rw [residual,dot_scale_r,dot_sub_r,dot_scale_r]
  rcases Nat.eq_zero_or_pos i with rfl|v
  · rw [show dot (f 0) (f t) = _ from c.echo,u.normal,mul_one,sub_self,mul_zero]
  rw [LastWindow.quiet u c.gap h (by omega),← dual,LastWindow.quiet u c.gap v
    (by omega),map_zero,mul_zero,sub_zero,mul_zero]

theorem normalized (u : Orbit f) (c : Split f t a b z) (p : 0 < b) (r : 0 < t) :
    dot (residual f t a b) (residual f t a b) = 1 := by
  have k : (b:ℂ)^2 = 1 - (a:ℂ)^2 := by
    exact_mod_cast (show b^2=1-a^2 by linarith [c.norm])
  have l : (b:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have h : dot (f t) (residual f t a b) = (b:ℂ) := by
    rw [residual,dot_scale_r,dot_sub_r,u.normal,dot_scale_r,← dual,
      show dot (f 0) (f t) = _ from c.echo,Complex.conj_ofReal,← pow_two,← k]
    field_simp
  rw [residual,dot_scale_l,dot_sub_l,dot_scale_l,← residual,orthogonal u c r,h,
    mul_zero,sub_zero,map_inv₀,Complex.conj_ofReal,inv_mul_cancel₀ l]

end ClockNetwork.LastForm
end

-- ClockLastFormBasis.lean

/-!
The orbit segment and its normalized residual constitute a complete orthonormal basis in dimension t+1, even for t=1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

def columns (f : ℕ → X → ℂ) (n : ℕ) (a b : ℝ) : Space n → X → ℂ
  | some i => f i.val
  | none => residual f (n+1) a b

def frame (f : ℕ → X → ℂ) (n : ℕ) (a b : ℝ) : Matrix X (Space n) ℂ :=
  fun x j => columns f n a b j x

section
local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem orthonormal (u : Orbit f) (c : Split f (n+1) a b z) (p : 0 < b) (i j : Space n) :
    dot (columns f n a b i) (columns f n a b j) = if i=j then 1 else 0 := by
  cases i with
  | none =>
    cases j with
    | none => rw [if_pos rfl]; exact normalized u c p (by omega)
    | some j =>
      rw [if_neg (by simp),← dual,show dot (columns f n a b (some j)) (columns f n a b none) = 0
        from orthogonal u c j.isLt,map_zero]
  | some i =>
    cases j with
    | none => rw [if_neg (by simp)]; exact orthogonal u c i.isLt
    | some j =>
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]; exact u.normal _
      rw [if_neg (by simpa using h)]
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun r => h (Fin.ext r)) with v|v
      · exact LastWindow.quiet u c.gap v (by omega)
      rw [← dual]
      exact (congrArg (conj : ℂ → ℂ) (LastWindow.quiet u c.gap v (by omega))).trans (map_zero _)

theorem isometry (u : Orbit f) (c : Split f (n+1) a b z) (p : 0 < b) :
    Iso (frame f n a b) := by
  ext i j
  rw [Matrix.one_apply]
  exact orthonormal u c p i j

theorem complete (u : Orbit f) (c : Split f (n+1) a b z) (p : 0 < b)
    (h : Fintype.card X = n+2) : frame f n a b * (frame f n a b)ᴴ = 1 := by
  have e : Space n ≃ X := Fintype.equivOfCardEq ((LateSign.size n).trans h.symm)
  exact (Matrix.mul_eq_one_comm_of_equiv e).mp (isometry u c p)

end

omit [Fintype X] in
theorem column (f : ℕ → X → ℂ) (n : ℕ) (a b : ℝ) (j : Space n) :
    frame f n a b *ᵥ ket j = columns f n a b j := by
  funext k
  simp [Matrix.mulVec,dotProduct,ket,frame]

end ClockNetwork.LastForm
end

-- ClockLastFormSpanning.lean

/-!
The d initial vectors span the model when b is positive. One more date then certifies the step on the entire space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

omit [Fintype X] in
theorem ket_ext {A B : Matrix X Y ℂ} (h : ∀ i, A *ᵥ ket i = B *ᵥ ket i) : A = B := by
  ext i j
  simpa [Matrix.mulVec,dotProduct,ket] using congrFun (h j) i

omit [Fintype X] in
theorem spanning {A B : Matrix X (Space n) ℂ} (p : 0 < b)
    (h : ∀ i, i ≤ n+1 → A *ᵥ orbit n a b z i = B *ᵥ orbit n a b z i) : A=B := by
  have r (i : Fin (n+1)) : A *ᵥ ket (some i) = B *ᵥ ket (some i) := by
    have v := h i.val i.isLt.le
    rw [LateSign.early _ _ _ (show i.val ≤ n by omega)] at v
    exact v
  apply ket_ext
  rintro (_|i)
  · have e : A *ᵥ start n = B *ᵥ start n := r 0
    have j := h (n+1) le_rfl
    rw [LateSign.wrap,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
      Matrix.mulVec_smul,Matrix.mulVec_smul,e,add_right_inj] at j
    exact smul_right_injective _ (show (b:ℂ) ≠ 0 by exact_mod_cast p.ne') j
  exact r i

theorem dates (c : Split f (n+1) a b z) (p : 0 < b) (h : i ≤ n+2) :
    frame f n a b *ᵥ orbit n a b z i = f i := by
  have r (j : ℕ) (e : j ≤ n+1) : frame f n a b *ᵥ orbit n a b z j = f j := by
    rcases e.eq_or_lt with rfl|g
    · rw [LateSign.wrap,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        LateSign.start,LateSign.extra,column,column]
      exact expand f _ _ p
    rw [LateSign.early _ _ _ (show j ≤ n by omega),column]
    rfl
  rcases h.eq_or_lt with rfl|h
  · rw [LateSign.relation n c.norm,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
      Matrix.mulVec_sub,Matrix.mulVec_smul,r _ (by omega),r _ (by omega),r _ (by omega)]
    exact c.next.symm
  exact r _ (by omega)

end ClockNetwork.LastForm
end

-- ClockLastFormCanonical.lean

/-!
Explicit unitary normal form for the entire pointed step, including the two-dimensional case. No additional unobserved block remains at maximal delay.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

theorem forward (U : Mat X) (x : X → ℂ) (w : ℂ) (i : ℕ) :
    adjust w (SignWindow.run U x) (i+1) = w • (U *ᵥ adjust w (SignWindow.run U x) i) := by
  rw [adjust,adjust,SignWindow.next,pow_succ',Matrix.mulVec_smul,smul_smul]

theorem canonical (h : Fintype.card X = n+2)
    (c : Coordinates (SignWindow.run U x) n w a b z) (p : 0 < b) :
    Carries (step n a b z) (start n) U x
      (frame (adjust w (SignWindow.run U x)) n a b) w := by
  have u := adjusted c.source c.phase
  refine ⟨isometry u c.law p,complete u c.law p h,c.phase,?_,?_⟩
  · rw [LateSign.start,column]
    change adjust w (SignWindow.run U x) 0 = x
    rw [adjust,pow_zero,one_smul,SignWindow.zero]
  apply spanning (a:=a) (z:=z) p
  intro i j
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    show step n a b z *ᵥ orbit n a b z i = orbit n a b z (i+1)
      from (SignWindow.next _ _ _).symm,
    dates c.law p (by omega),dates c.law p (by omega),forward]

theorem normal (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2)
    (q : ∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) :
    ∃ a b z, 0 < a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ Complex.normSq z = 1 ∧
      (z^(n+1)).im ≠ 0 ∧ Equivalent (step n a b z) (start n) U x := by
  have l : Witness (SignWindow.run U x) (n+1) :=
    (LastWindow.threshold u e h (by omega)).mp q
  obtain ⟨w,a,b,z,c⟩ := LastWindow.model (SignWindow.clock u e) h.le l.1
  obtain ⟨r,p,_⟩ := interior c l.2
  refine ⟨a,b,z,r,p,c.law.norm,c.law.unit,?_,_,_,canonical h c p⟩
  intro j
  have v := c.signal
  rw [j,abs_zero,mul_zero] at v
  exact l.2 (abs_eq_zero.mp v)

end ClockNetwork.LastForm
end

-- ClockLastFormRoot.lean

/-!
Changing the choice of step phase by a t-th root of unity rotates the residual phase by exactly that root.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

open LastWindow (left right)

omit [Fintype X] in
theorem combine (r w : ℂ) (f : ℕ → X → ℂ) :
    adjust r (adjust w f) = adjust (r*w) f := by
  funext i
  rw [adjust,adjust,adjust,mul_pow,smul_smul]

theorem twist (c : Split f t a b z) (p : 0 < a) (l : 0 < b)
    (r : Complex.normSq q = 1) (j : q^t = 1) : Split (adjust q f) t a b (q*z) := by
  refine ⟨?_,by rw [LastWindow.shifted,j,one_mul,c.echo],c.leak,c.norm,
    by rw [map_mul,r,c.unit,one_mul],?_,?_⟩
  · intro i i₀ i₁
    rw [LastWindow.shifted,c.gap i i₀ i₁,mul_zero]
  · have k : left (adjust q f) t a = left f t a := by
      rw [LastWindow.left,adjust,adjust,j,pow_zero,one_smul,one_smul]
      rfl
    have m : right (adjust q f) t a = q • right f t a := by
      rw [LastWindow.right,adjust,adjust,pow_succ,j,one_mul,pow_one,LastWindow.right,smul_sub,smul_comm q (a:ℂ)]
    rw [k,m,c.edge,smul_smul]
  rintro (e|e)
  · exact (p.ne' e).elim
  exact (l.ne' e).elim

theorem select (c : Coordinates f n w a b z) (p : 0 < a) (l : 0 < b)
    (u : Complex.normSq q = 1) (h : q^(n+1) = z^(n+1)) :
    ∃ v, Coordinates f n v a b q := by
  let r := q * conj z
  have e : Complex.normSq r = 1 := by rw [show r = q * conj z from rfl,
    map_mul,Complex.normSq_conj,c.law.unit,u,one_mul]
  have y : r^(n+1)=1 := by
    unfold r
    rw [mul_pow,h,← map_pow,mul_comm,LastWindow.cancel c.law.unit]
  have m : r*z=q := by
    have g : conj z*z=1 := by simpa using LastWindow.cancel c.law.unit 1
    rw [show r = q * conj z from rfl,mul_assoc,g,mul_one]
  have d := twist c.law p l e y
  rw [combine,m] at d
  exact ⟨_,c.source,by rw [map_mul,e,c.phase,one_mul],c.first,d⟩

end ClockNetwork.LastForm
end

-- ClockLastFormIdentify.lean

/-!
At maximal delay, the first return modulus and the oriented endpoint triangle classify the entire step and starting vector up to one basis and one global step phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

variable {g' : ℕ → Y → ℂ} {a' b' : ℝ} {w' : ℂ}

theorem injective_phase (n : ℕ) (p : 0 < LastSignal.radius (n+2) a)
    (e : LastSignal.axis a + (LastSignal.radius (n+2) a : ℂ) *
        ((-1:ℂ)^n * conj (z^(n+1))) =
      LastSignal.axis a + (LastSignal.radius (n+2) a : ℂ) *
        ((-1:ℂ)^n * conj (q^(n+1)))) : z^(n+1) = q^(n+1) := by
  have r : (LastSignal.radius (n+2) a:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [add_right_inj,mul_right_inj' r,mul_right_inj' (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))] at e
  exact (starRingEnd ℂ).injective e

theorem same_coordinates (c : Coordinates f n w a b z) (r : Coordinates g' n w' a' b' q)
    (p : (triangle f (n+1) (n+1)).im ≠ 0)
    (e : ‖lag f (n+1)‖ = ‖lag g' (n+1)‖)
    (k : triangle f (n+1) (n+1) = triangle g' (n+1) (n+1)) :
    ∃ u, Coordinates g' n u a b z := by
  obtain ⟨l,m,j⟩ := interior c p
  have y : a' = a := r.first.trans (e.symm.trans c.first.symm)
  subst a'
  have t : b' = b := by nlinarith [r.law.leak,r.law.norm,c.law.norm]
  subst b'
  rw [c.triangles,r.triangles,LastSignal.splitter n c.law.norm,LastSignal.splitter n r.law.norm] at k
  exact select r l m c.law.unit (injective_phase n j k)

theorem identify (h : BasisChange U) (e : dot x x = 1) (u : BasisChange V) (l : dot v v = 1)
    (p : Fintype.card X = n+2) (r : Fintype.card Y = n+2)
    (d : Witness (SignWindow.run U x) (n+1)) (g : Gap (SignWindow.run V v) (n+1)) :
    Equivalent U x V v ↔ data U x (n+1) = data V v (n+1) := by
  refine ⟨fun a => a.invariant _,fun b => ?_⟩
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock h e) p.le d.1
  obtain ⟨_,_,_,_,k⟩ := LastWindow.model (SignWindow.clock u l) r.le g
  obtain ⟨_,j⟩ := same_coordinates c k d.2 (congrArg Prod.fst b) (congrArg Prod.snd b)
  have i := (interior c d.2).2.1
  exact Equivalent.trans (Equivalent.flip ⟨_,_,canonical p c i⟩) ⟨_,_,canonical r j i⟩

end ClockNetwork.LastForm
end

-- ClockLastFormConverse.lean

/-!
The nondegenerate splitter with nonreal accumulated phase characterizes maximal delay in both directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

theorem Equivalent.gap (h : Equivalent U x V v) (t : ℕ) :
    Gap (SignWindow.run U x) t ↔ Gap (SignWindow.run V v) t := by
  unfold Gap
  have r (k : ℕ) : lag (SignWindow.run U x) k = 0 ↔ lag (SignWindow.run V v) k = 0 := by
    have a : ‖lag (SignWindow.run U x) k‖ = ‖lag (SignWindow.run V v) k‖ :=
      congrArg Prod.fst (h.invariant k)
    exact (norm_eq_zero.symm.trans ((iff_of_eq (congrArg (· = (0:ℝ)) a)).trans norm_eq_zero))
  simp only [r]

theorem Equivalent.product (h : Equivalent U x V v) (t : ℕ) :
    triangle (SignWindow.run U x) t t = triangle (SignWindow.run V v) t t :=
  congrArg Prod.snd (h.invariant t)

theorem Equivalent.witness (h : Equivalent U x V v) (t : ℕ) :
    Witness (SignWindow.run U x) t ↔ Witness (SignWindow.run V v) t := by
  rw [Witness,Witness,h.gap,h.product]

theorem classification (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2) :
    (∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) ↔
    ∃ a b z, 0 < a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ Complex.normSq z = 1 ∧
      (z^(n+1)).im ≠ 0 ∧ Equivalent (step n a b z) (start n) U x := by
  refine ⟨normal u e h,?_⟩
  rintro ⟨a,b,z,p,q,r,_,d,k⟩
  apply (LastWindow.threshold u e h (by omega)).mpr
  apply (k.witness (n+1)).mp
  refine ⟨fun i l y => LateSign.quiet a b z l (by omega),?_⟩
  apply abs_pos.mp
  change 0 < |(triangle (orbit n a b z) (n+1) (n+1)).im|
  rw [LateSign.signal n r,abs_of_pos p]
  exact mul_pos (by positivity) (abs_pos.mpr d)

end ClockNetwork.LastForm
end

-- ClockLastFormOrientation.lean

/-!
Inverting the step conjugates the triangle and preserves its absolute signal. Every delayed step is inequivalent to its inverse even after allowing a scalar phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

def Top (U : Mat X) (x : X → ℂ) (n : ℕ) :=
  Gap (SignWindow.run U x) (n+1) ∧
  |(triangle (SignWindow.run U x) (n+1) (n+1)).im| = LateSign.peak (n+2)

theorem Top.witness (p : Top U x n) : Witness (SignWindow.run U x) (n+1) := by
  refine ⟨p.1,abs_pos.mp ?_⟩
  rw [p.2]
  exact LastSignal.positive (by omega)

theorem Top.shape (p : Top U x n) (u : BasisChange U) (e : dot x x = 1)
    (d : Fintype.card X = n+2) : LastSignal.OptimalShape (SignWindow.run U x) (n+1) := by
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) d.le p.1
  exact (LastSignal.observable c).mp p.2

theorem Equivalent.optimum (h : Equivalent U x V v) (n : ℕ) : Top U x n ↔ Top V v n := by
  rw [Top,Top,h.gap,h.product]

theorem reversed (U : Mat X) (x : X → ℂ) (t : ℕ) :
    triangle (SignWindow.run Uᴴ x) t t = conj (triangle (SignWindow.run U x) t t) := by
  simp only [triangle,SignWindow.backwards,map_mul]

theorem Top.opposite (p : Top U x n) : Top Uᴴ x n := by
  refine ⟨fun i q r => ?_,?_⟩
  · rw [SignWindow.backwards,p.1 i q r,map_zero]
  rw [reversed,Complex.conj_im,abs_neg,p.2]

theorem distinct (p : Witness (SignWindow.run U x) t) : ¬ Equivalent U x Uᴴ x := by
  intro q
  have z := congrArg Complex.im (q.product t)
  rw [reversed,Complex.conj_im] at z
  exact p.2 (by linarith)

theorem Top.threshold (p : Top U x n) (u : BasisChange U) (e : dot x x = 1)
    (d : Fintype.card X = n+2) : ∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m :=
  (LastWindow.threshold u e d (by omega)).mpr p.witness

end ClockNetwork.LastForm
end

-- ClockLastFormTwo.lean

/-!
The sharp clocks constitute exactly two classes for every dimension. The representatives are inverses. Quotienting by reversal gives one class.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

theorem pair (u : BasisChange U) (e : dot x x = 1) (d : Fintype.card X = n+2)
    (p : Top U x n) (j : BasisChange V) (l : dot v v = 1) (k : Fintype.card Y = n+2) :
    Top V v n ↔ Equivalent U x V v ∨ Equivalent Uᴴ x V v := by
  constructor
  · intro r
    have a := p.shape u e d
    have b := r.shape j l k
    have g : ‖lag (SignWindow.run U x) (n+1)‖ = ‖lag (SignWindow.run V v) (n+1)‖ :=
      a.1.trans b.1.symm
    have t : (triangle (SignWindow.run U x) (n+1) (n+1)).re =
        (triangle (SignWindow.run V v) (n+1) (n+1)).re := by rw [a.2,b.2,g]
    rcases abs_eq_abs.mp (p.2.trans r.2.symm) with f | f
    · exact Or.inl ((identify u e j l d k p.witness r.1).mpr (Prod.ext g (Complex.ext t f)))
    right
    apply (identify (CycleMaximum.dual u) e j l d k p.opposite.witness r.1).mpr
    unfold data
    rw [SignWindow.backwards,Complex.norm_conj,reversed,g]
    have y : conj (triangle (SignWindow.run U x) (n+1) (n+1)) =
        triangle (SignWindow.run V v) (n+1) (n+1) :=
      Complex.ext t (by rw [Complex.conj_im,f,neg_neg])
    rw [y]
  rintro (m|m)
  · exact (m.optimum n).mp p
  exact (m.optimum n).mp p.opposite

def representative (n : ℕ) := step n (stay (n+2)) (leak (n+2)) (LateSign.turn n)

theorem representatives (n : ℕ) :
    BasisChange (representative n) ∧ Top (representative n) (start n) n ∧
    Top (representative n)ᴴ (start n) n ∧
    ¬ Equivalent (representative n) (start n) (representative n)ᴴ (start n) := by
  obtain ⟨p,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  have q : Top (representative n) (start n) n :=
    ⟨fun i l e => LateSign.quiet _ _ _ l (by omega),LateSign.strength n h p⟩
  exact ⟨LateSign.valid n h (LateSign.turn_unit n),q,q.opposite,distinct q.witness⟩

theorem two_classes (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2) :
    Top U x n ↔ Equivalent (representative n) (start n) U x ∨
      Equivalent (representative n)ᴴ (start n) U x :=
  pair (representatives n).1 (LateSign.ready n) (LateSign.size n)
    (representatives n).2.1 u e h

theorem extremizers (u : BasisChange U) (e : dot x x = 1) (h : Fintype.card X = n+2)
    (s : ℕ) :
    ((∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) ∧
      LastSignal.success (SignWindow.run U x) s (s+(n+1)) (s+2*(n+1)) =
        LastSignal.best (n+2)) ↔
      Equivalent (representative n) (start n) U x ∨
      Equivalent (representative n)ᴴ (start n) U x := by
  rw [← two_classes u e h,LastSignal.success,LastSignal.center (SignWindow.clock u e),
    LastSignal.best,add_right_inj,div_left_inj' (by positivity : Real.sqrt 3 ≠ 0)]
  refine ⟨fun p => ⟨?_,p.2⟩,fun p => ⟨p.threshold u e h,p.2⟩⟩
  exact ((LastWindow.threshold u e h (by omega)).mp p.1).1

end ClockNetwork.LastForm
end
