import Direction.Window

-- ClockUnitaryClockPhase.lean

/-!
A finite matrix always misses a phase on the circle. Pigeonhole a set of distinct roots of unity against its finite spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

theorem regular (U : Mat X) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ IsUnit (z • (1:Mat X) - U) := by
  let S := spectrum ℂ U
  letI : Fintype S := U.finite_spectrum.fintype
  let d := Fintype.card S
  have e : ∃ i : Fin (d+1), BandClock.node i ∉ S := by
    by_contra! h
    let a : Fin (d+1) → S := fun i => ⟨_,h i⟩
    have p : Function.Injective a := fun _ _ e => BandClock.injective (congrArg Subtype.val e)
    have q := Fintype.card_le_of_injective a p
    rw [Fintype.card_fin] at q
    exact (Nat.not_succ_le_self d) q
  obtain ⟨i,p⟩ := e
  refine ⟨BandClock.node i,?_,?_⟩
  · exact (show Complex.normSq (BandClock.node i) = 1 by
      rw [Complex.normSq_eq_norm_sq,BandClock.unit,one_pow])
  rw [← Algebra.algebraMap_eq_smul_one]
  exact spectrum.notMem_iff.mp p

theorem inverse (p : IsUnit A) : ∃ B, A*B=1 ∧ B*A=1 := by
  obtain ⟨v,rfl⟩ := p
  exact ⟨↑v⁻¹,v.val_inv,v.inv_val⟩

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockCayley.lean

/-!
Use a regular phase to take a Hermitian Cayley transform. Only an ordinary Hermitian matrix spectral theorem will be needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

theorem phase_unit (X : Type) [Fintype X] (h : Complex.normSq z = 1) :
    BasisChange (z • (1:Mat X)) := by
  rw [BasisChange,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,
    one_mul,smul_smul,Complex.star_def,← Complex.normSq_eq_conj_mul_self,h,
    Complex.ofReal_one,one_smul]

theorem cross (h : BasisChange U) (e : BasisChange V) :
    (V-U)ᴴ * (Complex.I • (V+U)) = (Complex.I • (V+U))ᴴ * (V-U) := by
  unfold BasisChange at h e
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Complex.star_def,Complex.conj_I,Matrix.mul_smul,Matrix.smul_mul,
    sub_mul,mul_add,mul_add,h,e,add_mul,mul_sub,mul_sub,h,e,neg_smul]
  module

theorem hermitian (k : IsUnit A) (e : Aᴴ * B = Bᴴ * A) (h : H * A = B) :
    H.IsHermitian := by
  obtain ⟨D,t,_⟩ := inverse k
  rw [← h,Matrix.conjTranspose_mul,← mul_assoc] at e
  have p := congrArg (fun M => Dᴴ * M * D) e
  dsimp only at p
  rw [mul_assoc,mul_assoc, t,mul_one,← mul_assoc,← Matrix.conjTranspose_mul,t,
    Matrix.conjTranspose_one,one_mul,mul_assoc,mul_assoc,t,mul_one,
    ← mul_assoc,← Matrix.conjTranspose_mul,t,Matrix.conjTranspose_one,one_mul] at p
  exact p.symm

theorem transform (h : BasisChange U) : ∃ z : ℂ, ∃ H : Mat X, H.IsHermitian ∧
    H * (z • (1:Mat X) - U) = Complex.I • (z • (1:Mat X) + U) := by
  obtain ⟨z,p,k⟩ := regular U
  obtain ⟨D,_,r⟩ := inverse k
  let H := Complex.I • (z • (1:Mat X) + U) * D
  have q : H * (z • (1:Mat X) - U) = Complex.I • (z • (1:Mat X) + U) := by
    unfold H
    rw [mul_assoc,r,mul_one]
  exact ⟨z,H,hermitian k (cross h (phase_unit X p)) q,q⟩

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockBasis.lean

/-!
Conjugating the Cayley equation by a Hermitian eigenbasis reduces all off-diagonal constraints to scalar equations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

def basis (V A : Mat X) := Vᴴ * A * V

theorem diagonalize (h : H.IsHermitian) :
    ∃ (V : Mat X) (f : X → ℝ), BasisChange V ∧
      basis V H = Matrix.diagonal (fun i => (f i:ℂ)) := by
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,?_,?_⟩
  · exact Matrix.mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2)
  exact h.star_mul_self_mul_eq_diagonal

theorem product (v : BasisChange V) (A B : Mat X) :
    basis V (A*B) = basis V A * basis V B := by
  have e := Matrix.mul_eq_one_comm.mp v
  rw [basis,basis,basis,mul_assoc (Vᴴ*A),← mul_assoc V,← mul_assoc V,e,one_mul,
    ← mul_assoc,← mul_assoc]

theorem scalar (v : BasisChange V) (z : ℂ) :
    basis V (z • (1:Mat X)) = z • (1:Mat X) := by
  rw [basis,Matrix.mul_smul,mul_one,Matrix.smul_mul,show Vᴴ * V = 1 from v]

theorem transported (v : BasisChange V)
    (h : H * (z • (1:Mat X) - U) = Complex.I • (z • (1:Mat X) + U)) :
    basis V H * (z • (1:Mat X) - basis V U) =
      Complex.I • (z • (1:Mat X) + basis V U) := by
  have e := congrArg (basis V) h
  rw [product v] at e
  have k := scalar v z
  unfold basis at e k ⊢
  rwa [mul_sub,sub_mul,k,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,k] at e

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockNormal.lean

/-!
The transformed unitary is diagonal. Its entries have modulus one, with no nondegeneracy condition on the original spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

theorem off (f : X → ℝ) (h : Matrix.diagonal (fun i => (f i:ℂ)) * (z • (1:Mat X) - D) =
      Complex.I • (z • (1:Mat X) + D)) (i j : X) (p : i ≠ j) : D i j = 0 := by
  have e := congrArg (fun M : Mat X => M i j) h
  simp only [Matrix.diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.one_apply_ne p,smul_eq_mul,mul_zero,zero_sub,zero_add] at e
  have k : (f i:ℂ)+Complex.I ≠ 0 := by
    intro t
    have r := congrArg Complex.im t
    simp at r
  exact (mul_eq_zero.mp (show ((f i:ℂ)+Complex.I) * D i j = 0 by
    linear_combination -e)).resolve_left k

theorem entries (u : BasisChange D) (e : ∀ i j, i ≠ j → D i j = 0) :
    ∃ r : X → ℂ, (∀ i, Complex.normSq (r i) = 1) ∧ D = Matrix.diagonal r := by
  let r (i : X) := D i i
  have w : D = Matrix.diagonal r := by
    ext i j
    by_cases p : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ p,e i j p]
  refine ⟨r,?_,w⟩
  rw [BasisChange,w,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal] at u
  intro i
  have a := congrArg (fun M : Mat X => M i i) u
  simp only [Matrix.diagonal_apply_eq,Pi.star_apply,Complex.star_def,Matrix.one_apply_eq,
    ← Complex.normSq_eq_conj_mul_self] at a
  exact_mod_cast a

theorem diagonal (h : BasisChange U) :
    ∃ (V : Mat X) (r : X → ℂ), BasisChange V ∧ (∀ i, Complex.normSq (r i)=1) ∧
      basis V U = Matrix.diagonal r := by
  obtain ⟨z,H,c,q⟩ := transform h
  obtain ⟨V,f,v,b⟩ := diagonalize c
  have a := transported v q
  rw [b] at a
  have r := UnitaryAverage.compose (UnitaryAverage.compose (CycleMaximum.dual v) h) v
  obtain ⟨y,i,j⟩ := entries r (off f a)
  exact ⟨V,y,v,i,j⟩

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockEnergy.lean

/-!
Every finite unitary is a one-step phase evolution in some basis, with energies in [0,2π). The energy scale fixes the sampling interval at one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

open ToneRead (spin)

def level (z : ℂ) := if z.arg < 0 then 2 * Real.pi + z.arg else z.arg

theorem range (z : ℂ) : 0 ≤ level z ∧ level z < 2 * Real.pi := by
  unfold level
  split <;> constructor <;> linarith [Complex.neg_pi_lt_arg z,Complex.arg_le_pi z,Real.pi_pos]

theorem spin_level (w : Complex.normSq z = 1) : spin (level z) = z := by
  rw [Complex.normSq_eq_norm_sq] at w
  have r : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have p := ToneRead.polar z
  rw [r,Complex.ofReal_one,one_mul] at p
  have t : spin (2 * Real.pi) = 1 := by
    simp only [spin,rotation,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I]
  unfold level
  split
  · rw [ToneRead.add,t,one_mul,p]
  exact p

def Levels (F : X → ℝ) := ∀ i, 0 ≤ F i ∧ F i < 2 * Real.pi

def phases (F : X → ℝ) (t : ℝ) := Matrix.diagonal fun i => spin (F i * t)

theorem energy (h : BasisChange U) : ∃ (V : Mat X) (F : X → ℝ),
    BasisChange V ∧ Levels F ∧ basis V U = phases F 1 := by
  obtain ⟨V,r,v,n,e⟩ := diagonal h
  refine ⟨V,fun i => level (r i),v,fun i => range _,?_⟩
  simp only [phases,mul_one,spin_level (n _),e]

theorem shift (F : X → ℝ) (t : ℝ) : BasisChange (phases F t) := by
  rw [phases,BasisChange,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow,Complex.ofReal_one]

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockEvolution.lean

/-!
The integer step belongs to a continuous one-parameter phase group. The same basis works for every time and every input vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}

theorem sum_time (F : X → ℝ) (s t : ℝ) :
    phases F (s+t) = phases F s * phases F t := by
  simp only [phases,Matrix.diagonal_mul_diagonal,mul_add,ToneRead.add]

omit [Fintype X] in
theorem zero (F : X → ℝ) : phases F 0 = 1 := by
  rw [phases,← Matrix.diagonal_one]
  congr 1
  funext i
  simp [spin,rotation]

omit [Fintype X] in
theorem negative (F : X → ℝ) (t : ℝ) : phases F (-t) = (phases F t)ᴴ := by
  rw [phases,phases,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply,Complex.star_def,ToneRead.conj_spin,mul_neg]

theorem pow_time (F : X → ℝ) (t : ℝ) (n : ℕ) :
    (phases F t)^n = phases F (n*t) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,zero,pow_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,sum_time]

def evolution (V : Mat X) (F : X → ℝ) (t : ℝ) := V * phases F t * Vᴴ

theorem group (v : BasisChange V) (F : X → ℝ) (s t : ℝ) :
    evolution V F (s+t) = evolution V F s * evolution V F t := by
  simp only [evolution,sum_time,mul_assoc]
  rw [← mul_assoc Vᴴ,show Vᴴ * V = 1 from v,one_mul]

theorem unitary (v : BasisChange V) (F : X → ℝ) (t : ℝ) :
    BasisChange (evolution V F t) :=
  UnitaryAverage.compose (UnitaryAverage.compose v (shift F t)) (CycleMaximum.dual v)

theorem continuous (V : Mat X) (F : X → ℝ) : Continuous (evolution V F) := by
  have h : Continuous (phases F) := by
    apply continuous_matrix
    intro i j
    simp only [phases,Matrix.diagonal_apply,spin,rotation]
    split <;> fun_prop
  exact (continuous_const.mul h).mul continuous_const

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockModel.lean

/-!
A continuous model of a prescribed unitary step, including the adjoint for negative time and arbitrary real starting origins.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}

structure Model (U : Mat X) where
  V : Mat X
  F : X → ℝ
  valid : BasisChange V
  bounded : Levels F
  match_step : basis V U = phases F 1

theorem realize (h : BasisChange U) : Nonempty (Model U) := by
  obtain ⟨W,G,v,b,e⟩ := energy h
  exact ⟨W,G,v,b,e⟩

def drive (C : Model U) := evolution C.V C.F

theorem origin (C : Model U) : drive C 0 = 1 := by
  rw [drive,evolution,zero,mul_one,Matrix.mul_eq_one_comm.mp C.valid]

theorem one (C : Model U) : drive C 1 = U := by
  have e := Matrix.mul_eq_one_comm.mp C.valid
  rw [drive,evolution,← C.match_step,basis,← mul_assoc,← mul_assoc,e,one_mul,
    mul_assoc,e,mul_one]

theorem adjoint (C : Model U) (s : ℝ) : drive C (-s) = (drive C s)ᴴ := by
  simp only [drive,evolution,negative,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem samples (C : Model U) (n : ℕ) :
    drive C n = U^n ∧ drive C (-(n:ℝ)) = Uᴴ^n := by
  have e : drive C n = U^n := by
    induction n with
    | zero => rw [Nat.cast_zero,origin,pow_zero]
    | succ n ih =>
      have k : drive C ((n:ℝ)+1) = drive C n * drive C 1 := group C.valid _ _ _
      rw [Nat.cast_succ,k,ih,one,pow_succ]
  exact ⟨e,by rw [adjoint,e,Matrix.conjTranspose_pow]⟩

theorem transport (C : Model U) (s : ℝ) :
    C.Vᴴ * drive C s = phases C.F s * C.Vᴴ := by
  rw [drive,evolution,← mul_assoc,← mul_assoc,show C.Vᴴ*C.V=1 from C.valid,one_mul]

theorem commutes (C : Model U) (s : ℝ) : Commute (drive C s) U := by
  have h : drive C s * drive C 1 = drive C 1 * drive C s := by
    rw [drive,← group C.valid,← group C.valid,add_comm]
  rwa [one] at h

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockShell.lean

/-!
Energy-r labels on the first system are paired with energy 2π−r on the second. The code uses one partner per basis label and tolerates degenerate levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell)
variable {Z : Type} [Fintype Z] {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}

def partner (C : Model U) (i : X) := 2 * Real.pi - C.F i
def total (C : Model U) (x : X × X) := C.F x.1 + partner C x.2
def localLaw (C : Model U) (x : X × X) := C.F x.1

def embed (C : Model U) : Matrix (X × X) X ℂ :=
  fun p j => if p.1=p.2 then C.Vᴴ p.1 j else 0

theorem bounds (C : Model U) (i : X) :
    (0 ≤ C.F i ∧ C.F i < 2*Real.pi) ∧ 0 < partner C i ∧ partner C i ≤ 2*Real.pi := by
  have w := C.bounded i
  unfold partner
  exact ⟨w,by linarith [w.2],by linarith [w.1]⟩

theorem shell (C : Model U) : Shell (embed C) (total C) (2*Real.pi) := by
  rintro ⟨i,j⟩ l h
  have e : i=j := by
    by_contra w
    exact h (by simp [embed,w])
  simp [total,partner,e]

theorem encoded (C : Model U) : Iso (embed C) := by
  have w : C.Vᴴᴴ * C.Vᴴ = 1 := CycleMaximum.dual C.valid
  rw [Iso,← w]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single x]
  · simp [embed]
  · intro y _ p
    simp [embed,p.symm]
  simp

omit [Fintype X] in
theorem row (L : Y → ℝ) (t : ℝ) (E : Matrix Y X ℂ) (i : Y) (k : X) :
    (phases L t * E) i k = spin (L i * t) * E i k := by
  rw [phases,Matrix.diagonal_mul]

theorem relative (C : Model U) (t : ℝ) :
    phases (localLaw C) t * embed C = embed C * drive C t := by
  ext ⟨i,j⟩ k
  rw [row,Matrix.mul_apply]
  by_cases p : i=j
  · subst j
    have w := congrArg (fun M : Mat X => M i k) (transport C t)
    dsimp only at w
    rw [phases,Matrix.diagonal_mul,Matrix.mul_apply] at w
    simp only [embed,if_true,localLaw]
    exact w.symm
  simp [embed,p]

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockPhysical.lean

/-!
Translate one system only. For every initial density matrix and every real delay the joint state is stationary and both source marginals are unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell)
variable {Z : Type} [Fintype Z] {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}

open FrameShell (send keepLeft keepRight)

def source (C : Model U) (A : Mat X) (t : ℝ) :=
  ExchangeRead.shifted (localLaw C) (FrameShell.send (embed C) A) t

theorem phase_action (F : X → ℝ) (A : Mat X) (t : ℝ) :
    ExchangeRead.shifted F A t = changeBasis (phases F t) A := by
  ext i j
  rw [changeBasis,phases,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

theorem translate (C : Model U) (A : Mat X) (t : ℝ) :
    source C A t = FrameShell.send (embed C) (changeBasis (drive C t) A) := by
  rw [source,phase_action,FrameShell.send,changeBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,
    relative,Matrix.mul_assoc _ A,Matrix.mul_assoc,Matrix.mul_assoc A,
    ← Matrix.conjTranspose_mul,relative]
  simp only [FrameShell.send,changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def Physical (C : Model U) (A : Mat X) (t : ℝ) :=
  State (source C A t) ∧ ExchangeRead.Stationary (total C) (source C A t) ∧
    keepLeft (source C A t) = keepLeft (FrameShell.send (embed C) A) ∧
    keepRight (source C A t) = keepRight (FrameShell.send (embed C) A)

theorem physical (C : Model U) (p : State A) (t : ℝ) : Physical C A t := by
  refine ⟨?_,?_,FrameShell.marginals (F:=C.F) (G:=partner C) (FrameShell.confined (shell C) A) t⟩
  · rw [translate]
    exact FrameShell.state (encoded C) (FrameShell.valid_frame (unitary C.valid C.F t) p)
  rw [translate]
  exact FrameShell.confined (shell C) _

theorem sampled (C : Model U) (A : Mat X) (n : ℕ) :
    source C A n = FrameShell.send (embed C) (changeBasis (U^n) A) ∧
    source C A (-(n:ℝ)) = FrameShell.send (embed C) (changeBasis (Uᴴ^n) A) := by
  rw [translate,translate,(samples C n).1,(samples C n).2]
  exact ⟨rfl,rfl⟩

end ClockNetwork.UnitaryClock
end

-- ClockUnitaryClockLaboratory.lean

/-!
The full source theorem. One encoding and one continuous group work simultaneously for all states and times. The two systems have equal dimension, with no requirement that the matched subspace exhaust the energy shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell)
variable {Z : Type} [Fintype Z] {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}

theorem support (C : Model U) (A : Mat X) (t : ℝ) (p q : X × X)
    (h : source C A t p q ≠ 0) : total C p = 2*Real.pi ∧ total C q = 2*Real.pi := by
  rw [translate] at h
  by_contra e
  apply h
  simp only [FrameShell.send,Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases a : embed C p j = 0
  · simp [a]
  have b : embed C q i = 0 := by
    by_contra b
    exact e ⟨shell C _ _ a,shell C _ _ b⟩
  simp [b]

theorem advance (C : Model U) (t : ℝ) (A : Mat X) (n : ℕ) :
    source C A (t+n) = FrameShell.send (embed C) (changeBasis (drive C t * U^n) A) ∧
    source C A (t-n) = FrameShell.send (embed C) (changeBasis (drive C t * Uᴴ^n) A) := by
  have e (x y : ℝ) : drive C (x+y) = drive C x * drive C y := group C.valid _ _ _
  rw [translate,translate,sub_eq_add_neg,e,e,(samples C n).1,(samples C n).2]
  exact ⟨rfl,rfl⟩

theorem laboratory (h : BasisChange U) :
    ∃ C : Model U, Iso (embed C) ∧ Shell (embed C) (total C) (2*Real.pi) ∧
      Continuous (drive C) ∧ drive C 0 = 1 ∧ drive C 1 = U ∧
      (∀ t, BasisChange (drive C t)) ∧ (∀ s t, drive C (s+t) = drive C s * drive C t) ∧
      (∀ A : Mat X, State A → ∀ t, Physical C A t) ∧
      (∀ A : Mat X, ∀ t, source C A t = FrameShell.send (embed C) (changeBasis (drive C t) A)) := by
  obtain ⟨C⟩ := realize h
  exact ⟨C,encoded C,shell C,continuous _ _,origin C,one C,unitary C.valid _,
    group C.valid _,fun _ => physical C,translate C⟩

end ClockNetwork.UnitaryClock
end
