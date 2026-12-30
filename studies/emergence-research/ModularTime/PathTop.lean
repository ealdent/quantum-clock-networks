import ModularTime.TerminalDecision

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n : ℕ}

def parity (l : List (J × Bool)) := (l.map fun v => sign v.2).prod

theorem parity_abs (l : List (J × Bool)) : |parity l| = 1 := by
  induction l with
  | nil => simp [parity]
  | cons v l ih =>
    simp only [parity,List.map_cons,List.prod_cons,abs_mul,abs_sign,one_mul] at ih ⊢
    exact ih

theorem no_raw (A : Lab J H) (l : List (J × Bool)) : raw A l (l.length+1) = 0 := by
  have d := raw_scale A l.reverse (l.length+1)
  rw [List.reverse_reverse,part_high _ _ _ (by simp),LinearMap.zero_apply,smul_zero] at d
  exact d

theorem raw_last (A : Lab J H) (l : List (J × Bool)) :
    raw A l l.length = parity l • applyWord A (l.map Prod.fst) A.g := by
  induction l with
  | nil => simp [raw,parity,applyWord]
  | cons v l ih =>
    rw [List.length_cons,raw,no_raw,zero_add,ih,map_smul,smul_smul]
    rfl

def route (p : Policy J n) (h : History n) :=
  ((itinerary p h).reverse.map Prod.fst, (leaf p h).1)

def endpoint (p : Policy J n) (h : History n) :=
  sign (leaf p h).2.1 * parity (itinerary p h).reverse

theorem endpoint_abs (p : Policy J n) (h : History n) : |endpoint p h| = 1 := by
  rw [endpoint,abs_mul,abs_sign,parity_abs,one_mul]

theorem flip_top (A : Lab J H) (p : Policy J n) (h : History n)
    (e : (leaf p h).2.1 ≠ (leaf p h).2.2) :
    terminal A (leaf p h) (raw A (itinerary p h).reverse n) =
    endpoint p h • refl A (route p h).2 (applyWord A (route p h).1 A.g) := by
  have u := raw_last A (itinerary p h).reverse
  rw [List.length_reverse,itinerary_length] at u
  rw [u,terminal,if_neg e,LinearMap.smul_apply,map_smul,smul_smul]
  rfl

theorem Moments.bottom (hm : Moments A B m) (nm : n < m)
    (mn : m-n ≤ n) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) :
    scale m n (m-n) • raw A (itinerary p h).reverse (m-n) =
      endpoint p h • refl A (route p h).2 (applyWord A (route p h).1 A.g) ∧
    scale m n (m-n) • raw B (itinerary p h).reverse (m-n) =
      endpoint p h • -refl B (route p h).2 (applyWord B (route p h).1 B.g) := by
  have e := hm.nonconstant nm mn a0 b0 p opt h
  have u := hm.exact nm a0 b0 p opt h le_rfl mn
  rw [show m-(m-n) = n by omega] at u
  rw [smul_neg,← flip_top A p h e,← flip_top B p h e,raw_col,raw_col,raw_col,raw_col,
    smul_comm (scale _ _ _) _ (col A _ _ _),smul_comm (scale _ _ _) _ (col B _ _ _),
    u.1,u.2,map_smul,map_smul,smul_neg]
  exact ⟨rfl,rfl⟩


end ModularTime.Horizon

