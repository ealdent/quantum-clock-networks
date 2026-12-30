import GowdySingleTrial

/-! # Sequential branches on the same system as a single finite measurement -/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

abbrev Tape (A : Type) (n : ℕ) := Fin n → A

def cons {n : ℕ} (i : A) (t : Tape A n) : Tape A (n+1) :=
  Fin.cons (α := fun _ : Fin (n+1) => A) i t

theorem sum_tape {M : Type} [AddCommMonoid M] (n : ℕ) (f : Tape A (n+1) → M) :
    ∑ t, f t = ∑ i, ∑ u, f (cons i u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)) f,Fintype.sum_prod_type]
  rfl

/-- Composition in chronological order. Each branch receives the
unnormalized output of its predecessor. -/
def chain (B : Instrument A E) : ∀ n : ℕ, Tape A n → (E →L[ℂ] E)
  | 0, _ => 1
  | n+1, t => chain B n (Fin.tail t) * B.branch (t 0)

theorem chain_cons (B : Instrument A E) (n : ℕ) (i : A) (t : Tape A n) (x : E) :
    chain B (n+1) (cons i t) x = chain B n t (B.branch i x) := by
  simp only [chain,cons,Fin.tail_cons,Fin.cons_zero,ContinuousLinearMap.mul_apply]

def shots (B : Instrument A E) (n : ℕ) : Instrument (Tape A n) E where
  branch := chain B n
  unit x := by
    induction n generalizing x with
    | zero => simp only [Fintype.sum_unique,chain,ContinuousLinearMap.one_apply]
    | succ n ih =>
      rw [sum_tape n]
      simp only [chain_cons,ih,B.unit]

def scalarChain (p : Model A) : ∀ n : ℕ, Tape A n → ℝ
  | 0, _ => 1
  | n+1, t => p.amp (t 0) * scalarChain p n (Fin.tail t)

theorem scalar_cons (p : Model A) (n : ℕ) (i : A) (t : Tape A n) :
    scalarChain p (n+1) (cons i t) = p.amp i * scalarChain p n t := by
  simp only [scalarChain,cons,Fin.tail_cons,Fin.cons_zero]

def iid (p : Model A) (n : ℕ) : Model (Tape A n) where
  amp := scalarChain p n
  unit := by
    induction n with
    | zero => simp only [Fintype.sum_unique,scalarChain,one_pow]
    | succ n ih =>
      rw [sum_tape n]
      simp only [scalar_cons,mul_pow,←Finset.mul_sum,ih,mul_one,p.unit]

theorem iid_cons (p : Model A) (n : ℕ) (i : A) (t : Tape A n) :
    (iid p (n+1)).chance (cons i t) = p.chance i * (iid p n).chance t := by
  simp only [Model.chance,iid,scalar_cons,mul_pow]

/-- Outcome probabilities for this single instrument. -/
def Instrument.born (B : Instrument A E) (x : E) (i : A) := ‖B.branch i x‖^2

theorem Instrument.born_unit (B : Instrument A E) {x : E} (hx : ‖x‖ = 1) :
    ∑ i, B.born x i = 1 := by rw [show (∑ i, B.born x i) = ‖x‖^2 from B.unit x,hx,one_pow]

/-- Coarse graining over any collection of output strings gives an effect. -/
def Instrument.mass (B : Instrument A E) (x : E) (F : Finset A) :=
  ∑ i ∈ F, B.born x i

theorem Instrument.mass_bounds (B : Instrument A E) {x : E} (hx : ‖x‖ = 1)
    (F : Finset A) : 0 ≤ B.mass x F ∧ B.mass x F ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · rw [← B.born_unit hx]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

#print axioms shots
#print axioms iid
#print axioms Instrument.mass_bounds

end ADM.Gowdy.Single
