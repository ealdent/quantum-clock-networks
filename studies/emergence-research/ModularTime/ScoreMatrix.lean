import ModularTime.PolicyEnergy

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n : ℕ}

structure Band (m n : ℕ) (q : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ i j, i+j < m → q i j = 0
  contract : ∀ (s t : Finset ℕ) (a b : ℕ → ℝ),
    2*(∑ i ∈ s, ∑ j ∈ t, a i * b j * q i j) ≤ cost n s a + cost n t b

def delta (A : Lab J H) (B : Lab J K) (p : Policy J n) (i j : ℕ) :=
  (block A p i j - block B p i j) / 2

theorem Moments.band (h : Moments A B m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) : Band m n (delta A B p) where
  zero i j d := by
    unfold delta
    have he : block A p i j = block B p i j :=
      sum_congr rfl fun v _ => h.cross _ _ _ _ d _
    rw [he,sub_self,zero_div]
  contract s t a b := by
    simp only [delta,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib]
    linarith [(abs_le.mp (budget a0 p s t a b)).2,(abs_le.mp (budget b0 p s t a b)).1]

def prob (A : Lab J H) (p : Policy J n) (h : History n) (b : Bool) :=
  ‖A.ask (leaf p h).1 b (output A (itinerary p h) A.g)‖^2

def score (A : Lab J H) (p : Policy J n) : ℝ := ∑ h,
  (sign (leaf p h).2.1 * prob A p h true + sign (leaf p h).2.2 * prob A p h false)

theorem score_eq (A : Lab J H) (p : Policy J n) :
    score A p = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), block A p i j := by
  have eq := block_sum A p (range (n+1)) (range (n+1)) (fun _ => 1) (fun _ => 1)
  simpa only [score,one_mul,combo,one_smul,col,decompose_tree,terminal_score,prob] using eq.symm

def total (n : ℕ) (q : ℕ → ℕ → ℝ) := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), q i j

theorem half_score (A : Lab J H) (B : Lab J K) (p : Policy J n) :
    (score A p - score B p)/2 = total n (delta A B p) := by
  simp only [total,delta,score_eq,sum_sub_distrib,← sum_div]


end ModularTime.Horizon

