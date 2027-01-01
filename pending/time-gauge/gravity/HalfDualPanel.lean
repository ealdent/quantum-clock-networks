import HalfDualWard
import HalfDualProbe
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Applying the grid lemma to a finite family of local ADM labels -/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight Grid
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1100000

structure Panel (G : L → Prop) (I : Finset ℕ) where
  obs : L → (ℕ → L) → ℂ
  first : ∀ a c b, obs (a-c) b = obs a b - obs c b
  scale : ∀ (r : ℝ) a b, obs (r • a) b = (r:ℂ) * obs a b
  side : ∀ i ∈ I, ∀ a c d b, obs a (Function.update b i (c-d)) =
    obs a (Function.update b i c) - obs a (Function.update b i d)
  balance : ∀ u a b, Movable G a → (∀ i, Movable G (b i)) →
    obs (hit a u) b + ∑ i ∈ I, obs a (Function.update b i (hit (b i) u)) = 0

namespace Panel
variable {G : L → Prop} {I : Finset ℕ} (P : Panel G I)

def profile (b : ℕ → L) (y : Profiles) := fun i => smear (y i) (b i)
def row (a : L) (b : ℕ → L) (x : R) (y : Profiles) := P.obs (smear x a) (profile b y)

theorem profile_set (b : ℕ → L) (y : Profiles) (i : ℕ) (c : L) :
    profile (Function.update b i c) y = Function.update (profile b y) i (smear (y i) c) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [profile,Function.update_self]
  · simp only [profile,Function.update_of_ne h]

theorem profile_bump (b : ℕ → L) (y : Profiles) (i : ℕ) (c : L) (t : R) :
    profile (Function.update b i c) (bumpAt t i y) =
      Function.update (profile b y) i (smear (y i) (smear t c)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [profile,Function.update_self,bumpAt,if_true,smear_smear]
  · simp only [profile,Function.update_of_ne h,bumpAt,if_neg h]

theorem first_zero (b : ℕ → L) : P.obs 0 b = 0 := by
  have h := P.first 0 0 b
  rw [show (0:L)-0 = 0 by ring,sub_self] at h
  exact h

theorem side_zero (i : ℕ) (hi : i ∈ I) (a : L) (b : ℕ → L) :
    P.obs a (Function.update b i 0) = 0 := by
  have h := P.side i hi a 0 0 b
  rw [show (0:L)-0 = 0 by ring,sub_self] at h
  exact h

theorem row_zero (b : ℕ → L) (x : R) (y : Profiles) : P.row 0 b x y = 0 := by
  rw [row,smear,mul_zero,P.first_zero]

theorem row_scale (a : L) (b : ℕ → L) (r : ℝ) (x : R) (y : Profiles) :
    P.row (r • a) b x y = (r:ℂ) * P.row a b x y := by
  have e : smear x (r • a) = r • smear x a := by
    apply region.extForm
    intro z
    rw [smear,smear,map_mul,map_smul,map_smul,map_mul,mul_smul_comm]
  rw [row,row,e,P.scale]

def head (t : R) (a : L) (b : ℕ → L) : Table :=
  fun n => P.row (hit a (t^n)) b

def extra (t : R) (a : L) (b : ℕ → L) (i : ℕ) : Table :=
  fun n => P.row a (Function.update b i (hit (b i) (t^n)))

theorem head_power (t : R) (a : L) (b : ℕ → L) (k n : ℕ) (x : R) (y : Profiles) :
    (front t ^ k) (P.head t a b) n x y = P.row (high t a k (t^n)) b x y := by
  induction k generalizing n x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (front t ^ k) (P.head t a b) (n+1) x y -
      (front t ^ k) (P.head t a b) n (t*x) y = _
    rw [ih,ih,pow_succ',high,row,row,row,smear_sub,smear_smear,P.first]

theorem extra_power (t : R) (a : L) (b : ℕ → L) (i : ℕ) (hi : i ∈ I)
    (k n : ℕ) (x : R) (y : Profiles) :
    (Grid.side t i ^ k) (P.extra t a b i) n x y =
      P.row a (Function.update b i (high t (b i) k (t^n))) x y := by
  induction k generalizing n y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (Grid.side t i ^ k) (P.extra t a b i) (n+1) x y -
      (Grid.side t i ^ k) (P.extra t a b i) n x (bumpAt t i y) = _
    rw [ih,ih,pow_succ',high,row,row,row,profile_set,profile_bump,profile_set,
      smear_sub,P.side i hi]

theorem test_balance (t : R) (a : L) (b : ℕ → L) (ha : Movable G a)
    (hb : ∀ i, Movable G (b i)) :
    P.head t a b + ∑ i ∈ I, P.extra t a b i = 0 := by
  funext n x y
  have e := P.balance (t^n) (smear x a) (profile b y) (ha.smear x)
    (fun i => (hb i).smear (y i))
  simp only [Pi.add_apply,Finset.sum_apply,head,extra,row,profile_set,Pi.zero_apply]
  simpa only [profile,hit_smear] using e

theorem test_bounded (t : R) (b : ℕ → L) :
    ∃ k : ℕ, ∀ a i, i ∈ I → (Grid.side t i ^ k) (P.extra t a b i) = 0 := by
  obtain ⟨k,hk⟩ := finite_threshold I (fun i n => ∀ u, high t (b i) n u = 0)
    (fun i _ => by
      obtain ⟨n,hn⟩ := high_finite (b i)
      exact ⟨n,hn t⟩)
  refine ⟨k,?_⟩
  intro a i hi
  funext n x y
  rw [P.extra_power t a b i hi,hk _ le_rfl i hi,row,profile_set,
    show smear (y i) 0 = 0 by rw [smear,mul_zero],P.side_zero i hi]
  rfl

abbrev Active := {a : L // Negative a}
abbrev Background (G : L → Prop) := {b : ℕ → L // ∀ i, Movable G (b i)}

def ward (s : Stable G) (t : R) : Ward t I Active (Background G) where
  base a b _ := P.row a.val b.val
  head a b := P.head t a.val b.val
  extra a b := P.extra t a.val b.val
  same _ _ _ := rfl
  balance a b := P.test_balance _ _ _ (a.property.movable s.low) b.property
  bounded b := by
    obtain ⟨k,hk⟩ := P.test_bounded t b.val
    exact ⟨k,fun a => hk a.val⟩
  freeze b i _ n := by
    refine ⟨⟨Function.update b.val i (hit (b.val i) (t^n)),?_⟩,fun _ => rfl⟩
    intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact (b.property i).hit s _
    · rw [Function.update_of_ne h]
      exact b.property j
  leading a := by
    obtain ⟨r,hr⟩ := a.property.probes
    refine ⟨r,?_⟩
    intro k hk
    obtain ⟨d,hd,e⟩ := hr k hk
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    refine ⟨k.factorial,hn,⟨d,hd⟩,?_⟩
    intro b
    constructor
    · funext n x y
      change (front t ^ (k+1)) (P.head t d b.val) n x y = 0
      rw [P.head_power,(e t).1,P.row_zero]
    · funext x y
      change (front t ^ k) (P.head t d b.val) 0 x y =
        (k.factorial:ℂ) * P.row a.val b.val ((chart.d 0 t)^k * x) y
      rw [P.head_power,pow_zero,(e t).2,P.row_scale,Complex.ofReal_natCast,
        row,row,smear_smear]

theorem vanish (s : Stable G) {a : L} (ha : Negative a) {b : ℕ → L}
    (hb : ∀ i, Movable G (b i)) : P.obs a b = 0 := by
  have v (t : R) : ∃ k : ℕ, ∀ x : R, P.obs (smear ((chart.d 0 t)^k * x) a) b = 0 := by
    obtain ⟨k,e⟩ := (P.ward s t).vanish ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨k,?_⟩
    intro x
    have h : P.obs (smear ((chart.d 0 t)^k * x) a) (profile b (fun _ => 1)) = 0 :=
      congrFun (congrFun (congrFun e 0) x) (fun _ => 1)
    rwa [show profile b (fun _ => 1) = b from funext fun i => smear_one (b i)] at h
  obtain ⟨k,hk⟩ := v (TorusSpace.sn 0)
  obtain ⟨l,hl⟩ := v (TorusSpace.cs 0)
  have cp : IsCoprime (chart.d 0 (TorusSpace.sn 0)) (chart.d 0 (TorusSpace.cs 0)) := by
    rw [d_sn,d_cs,if_pos rfl,if_pos rfl]
    refine ⟨TorusSpace.cs 0,-TorusSpace.sn 0,?_⟩
    rw [← circle 0]
    ring
  obtain ⟨x,y,e⟩ := cp.pow (m:=k) (n:=l)
  rw [mul_comm x,mul_comm y] at e
  have d (f g : R) : P.obs (smear (f+g) a) b = P.obs (smear f a) b + P.obs (smear g a) b := by
    have h := P.first (smear (f+g) a) (smear g a) b
    rw [show smear (f+g) a - smear g a = smear f a by unfold smear; rw [map_add]; ring] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have h := d (chart.d 0 (TorusSpace.sn 0)^k * x) (chart.d 0 (TorusSpace.cs 0)^l * y)
  rwa [hk,hl,e,smear_one,zero_add] at h

#print axioms head_power
#print axioms extra_power
#print axioms ward
#print axioms vanish
end Panel
end ADM.Quantum.Half.Dual
