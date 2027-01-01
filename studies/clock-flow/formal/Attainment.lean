import ClockFlow.Stability
import ClockFlow.Links

/-! Every ordered response attains the collective ceiling.
This also proves that scalar strengths cannot determine the listing. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
open scoped ComplexConjugate
variable {P : Type*} {l : List P} {r : P → ℝ} {x : P → ℂ} {u v : ℂ}

theorem telescope
    (paths : Links I x (fun i => r i * x i) l u v) :
    let p := (l.map (fun i => 1+I*r i)).prod
    v * conj p = u * p := by
  induction l generalizing u with
  | nil =>
    have e : v = u := paths
    simp [e]
  | cons i l ih =>
    rw [Links] at paths
    have step := ih paths.2
    have start := paths.1
    simp only [smul_eq_mul] at start step
    simp only [List.map_cons,List.prod_cons,map_mul,map_add,map_one,conj_I,conj_ofReal]
    rw [← start]
    linear_combination (1 + -I * r i) * step

theorem center_phase (u p : ℂ)
    (h : (1+I*u)*conj p = (1-I*u)*p) : u.re*p.re = p.im := by
  have e := congrArg im h
  simp [mul_im] at e
  linarith

variable [Fintype P] {S : Matrix P P ℝ}

def kernel (S : Matrix P P ℝ) := Matrix.of fun i j => (S i j : ℂ)*I

theorem law (resp : Responds r S x) :
    Balanced (kernel S) 1 x (-∑ j, (r j:ℂ)*x j) (fun i => r i * x i) := by
  refine ⟨neg_add_cancel _,fun i => ?_⟩
  rw [resp i]
  unfold act
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp [kernel]
  ring

theorem attained (h : Safe r) (resp : Responds r S x) (order : Line (kernel S) I l) :
    reading r x = limit r univ := by
  classical
  have paths := (order.ring I_ne_zero _ _ _ _).mp (law resp)
  have eq := telescope paths
  have he : l.toFinset = univ := by ext; simp [order.covers]
  have ep : (l.map fun i => 1+I*r i).prod = wave r univ := by
    rw [← List.prod_toFinset _ order.nodup, he]
    rfl
  dsimp only at eq
  rw [ep, smul_eq_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at eq
  have val := center_phase _ _ eq
  rw [limit, eq_div_iff (h.regular univ).ne']
  simpa [reading,re_sum] using val

theorem optimum_iff (h : Safe r) (s : Census.Signs S) (resp : Responds r S x)
    {m : ℝ} (hm : 0 < m) (small : m ≤ 1) (floor : ∀ i, m ≤ r i) :
    reading r x = limit r univ ↔ ∃ order, Line (kernel S) I order := by
  constructor
  · intro eq
    apply one_reading h s resp hm small floor _ I_ne_zero
    rw [eq,sub_self]
    positivity
  · rintro ⟨order,line⟩
    exact attained h resp line

end ClockFlow.Envelope
