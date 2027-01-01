import GowdyVolumeUVFieldOnly

/-! # Integer repetitions of a single field gate -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

/-- Each frequency is tested at just one strength per slice. -/
structure Fixed (U : ℝ → ℝ → Op State) (S : Set ℝ) (a : ℝ) (G : ℝ → ℝ)
    (T : State →L[ℂ] State) : Prop where
  now : ∀ n x, T (field n (G a) x) = field n (G a) (T x)
  later : ∀ b ∈ S, ∀ n x, T (probe U a b n (G b) x) = probe U a b n (G b) (T x)

theorem field_add (n : ℕ) (g h : ℝ) (x : State) :
    field n g (field n h x) = field n (g+h) x := by
  apply VolumeUVDirect.constLift_comp
  intro y
  rw [← push_trans,Product.site_trans]
  rfl

theorem probe_add (hu : Propagates U) (a b : ℝ) (n : ℕ) (g h : ℝ) (x : State) :
    probe U a b n g (probe U a b n h x) = probe U a b n (g+h) x := by
  rw [probe_apply,probe_apply,probe_apply,hu.compose,hu.self,field_add]

def Respects (T : State →L[ℂ] State) (F : ℝ → Op State) (g : ℝ) : Prop :=
  ∀ x, T (F g x) = F g (T x)

variable {F : ℝ → Op State} {g : ℝ}

theorem Respects.neg (h : Respects T F g) (hf : ∀ g r x, F g (F r x) = F (g+r) x) :
    Respects T F (-g) := by
  have hz (x : State) : F 0 x = x := (F 0).injective (by rw [hf,zero_add])
  intro x
  apply (F g).injective
  rw [← h (F (-g) x),hf,hf,add_neg_cancel,hz,hz]

theorem Respects.integer (h : Respects T F g) (hf : ∀ g r x, F g (F r x) = F (g+r) x)
    (m : ℤ) : Respects T F (m*g) := by
  have hz (x : State) : F 0 x = x := (F 0).injective (by rw [hf,zero_add])
  have hn (i : ℕ) : Respects T F (i*g) := by
    induction i with
    | zero => intro x; rw [Nat.cast_zero,zero_mul,hz,hz]
    | succ i ih =>
      intro x
      rw [Nat.cast_succ,add_mul,one_mul,← hf,ih,h x,hf]
  cases m with
  | ofNat i => simpa only [Int.ofNat_eq_coe,Int.cast_natCast] using hn i
  | negSucc i =>
    simpa only [Int.cast_negSucc,Nat.cast_succ,neg_mul] using (hn (i+1)).neg hf

theorem Fixed.reference (h : Fixed U S a G T) (n : ℕ) (m : ℤ) :
    Respects T (field n) (m*G a) :=
  Respects.integer (h.now n) (field_add n) m

theorem Fixed.moved (h : Fixed U S a G T) (hu : Propagates U) (hb : b ∈ S)
    (n : ℕ) (m : ℤ) : Respects T (probe U a b n) (m*G b) :=
  Respects.integer (h.later b hb n) (probe_add hu a b n) m

theorem respects_sandwich {r : ℝ} (h : Respects T (field n) g)
    (h' : Respects T (probe U a b n) r) (x : State) :
    T (sandwich U a b n g r x) = sandwich U a b n g r (T x) := by
  simp only [sandwich,LinearIsometryEquiv.trans_apply]
  rw [h.neg (field_add n) _,h' _,h x]

#print axioms field_add
#print axioms probe_add
#print axioms Respects.neg
#print axioms Respects.integer
#print axioms Fixed.reference
#print axioms Fixed.moved
#print axioms respects_sandwich

end ADM.Gowdy.VolumeUV.Rigidity
