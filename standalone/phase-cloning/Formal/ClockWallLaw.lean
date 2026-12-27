import Formal.ClockWallGround

/-!
The clock and message statistics persist on the full product space.
Each token pattern has q colorings. No record probabilities are
conditioned on seeing a defect, its color or a bound origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} (f : Policy (graph n) B)

def put (c : ZMod q) (y : State (graph n) B) : Space n q B :=
  (texture y.1 c, y.2)

def readAt (P : State (graph n) B → Prop) (z : Space n q B) :=
  ∃ t, walls z.1 = {t} ∧ P (t,z.2)

variable (p : (n:ZMod q) ≠ 0)
include p

theorem placed (c : ZMod q) (a : Good f) : Legal f (put c a.val) :=
  ⟨_,one _ _ p,a.property⟩

theorem read (P : State (graph n) B → Prop) (c : ZMod q) (y : State (graph n) B) :
    readAt P (put c y) ↔ P y := by
  simp [readAt,put,one _ _ p]

def place (f : Policy (graph n) B) (p : (n:ZMod q) ≠ 0) :
    ZMod q × Good f ↪ Space n q B where
  toFun v := put v.1 v.2.val
  inj' := by
    rintro ⟨c,⟨⟨t,x⟩,v⟩⟩ ⟨d,⟨⟨i,y⟩,w⟩⟩ e
    have k : texture t c = texture i d := congrArg Prod.fst e
    have a : t = i := by
      have z := congrArg walls k
      rw [one _ _ p,one _ _ p,singleton_inj] at z
      exact z
    subst i
    have h := congrFun k t
    rw [color,color] at h
    have b : x = y := congrArg Prod.snd e
    subst y; subst d; rfl

theorem scope (z : Space n q B) : z ∈ Set.range (place f p) ↔ Legal f z := by
  constructor
  · rintro ⟨⟨c,a⟩,rfl⟩; exact placed f p c a
  rintro ⟨t,k,v⟩
  refine ⟨(z.1 t,⟨(t,z.2),v⟩),Prod.ext ?_ rfl⟩
  exact (recover z.1 t (fun j e => by rw [← mem_walls,k,mem_singleton]; exact e)).symm

variable [NeZero q] [Fintype B]

theorem sum_on {Y : Type} [AddCommMonoid Y] (w : Space n q B → Y)
    (e : ∀ z, ¬Legal f z → w z = 0) :
    ∑ z, w z = ∑ c : ZMod q, ∑ a : Good f, w (put c a.val) := by
  rw [← Fintype.sum_prod_type' (fun c a => w (put c (a:Good f).val))]
  symm
  exact Fintype.sum_of_injective (place f p) (place f p).injective _ _ (fun z h =>
    e z (mt (scope f p z).mpr h)) (fun _ => rfl)

def base (q : ℕ) := ((Real.sqrt q : ℂ)⁻¹)

def ground (q : ℕ) : Space n q B → ℂ := flat f (base q * level f)

omit [Fintype B] [NeZero n] [Fact (2 < n)] p in
theorem scale : q * Complex.normSq (base q) = 1 := by
  have h : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp [base,Complex.normSq_ofReal,← sq,mul_inv_cancel₀ h]

theorem law (P : State (graph n) B → Prop) :
    (∑ z, if readAt P z then Complex.normSq (ground f q z) else 0) = Token.chance f P := by
  rw [sum_on f p _ (fun a e => by simp [ground,flat,e])]
  have k (c : ZMod q) (a : Good f) :
      (if readAt P (put c a.val) then Complex.normSq (ground f q (put c a.val)) else 0) =
        Complex.normSq (base q) * (if P a.val then (1:ℝ) else 0) / count f := by
    rw [ground,flat,if_pos (placed f p c a),read p,Complex.normSq_mul,level_sq]
    split <;> ring
  simp only [k,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [counting,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,div_eq_mul_inv,mul_sum,sum_mul,
    ← mul_assoc,scale,one_mul]

theorem minimizes : weight (ground f q) = 1 ∧ energy f (ground f q) = 0 ∧
    H f (ground f q) = ground f q := by
  have e : energy f (ground f q) = 0 := flat_zero f p _
  refine ⟨?_,e,eig f p e⟩
  have k := law f p (fun _ => True)
  rw [Token.chance] at k
  simp only [if_true] at k
  refine Eq.trans ?_ (k.trans (Token.unit f))
  apply sum_congr rfl
  intro z _
  split
  · rfl
  next h =>
    have n : ¬Legal f z := fun ⟨i,d,_⟩ => h ⟨i,d,trivial⟩
    simp [ground,flat,n]

end ClockNetwork.Wall
