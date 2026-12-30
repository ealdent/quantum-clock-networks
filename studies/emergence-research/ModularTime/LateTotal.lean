import ModularTime.LateShift
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def basis (n : ℕ) (x : ℝ) := cos (x*(n*(2*π)))

@[fun_prop] theorem basis_cont (n : ℕ) : Continuous (basis n) := by unfold basis; fun_prop

theorem approx {f : ℝ → ℝ} (hf : Continuous f) {e : ℝ} (he : 0 < e) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc (1/2:ℝ) 1,
      |p.eval (basis 1 x) - f x| < e := by
  let G := fun t => f (1-arccos t/(2*π))
  obtain ⟨p,u⟩ := exists_polynomial_near_of_continuousOn (-1) 1 G
    (by unfold G; fun_prop) e he
  refine ⟨p,?_⟩
  intro x hx
  have h : 0 ≤ 2*π-x*(2*π) := by nlinarith [hx.2,pi_pos]
  have r : 2*π-x*(2*π) ≤ π := by nlinarith [hx.1,pi_pos]
  have eq : G (basis 1 x) = f x := by
    simp only [G,basis,Nat.cast_one,one_mul]
    rw [← cos_two_pi_sub,arccos_cos h r]
    congr 1
    field_simp
    ring
  rw [← eq]
  exact u _ (abs_le.mp (abs_cos_le_one _))

structure Test (T : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ f g, Continuous f → Continuous g → T (fun x => f x + g x) = T f + T g
  scale : ∀ c f, T (fun x => c * f x) = c * T f
  bound : ∃ M : ℝ, 0 < M ∧ ∀ f, Continuous f → ∀ r : ℝ,
        (∀ x ∈ Icc (1/2:ℝ) 1, |f x| ≤ r) → |T f| ≤ M*r

namespace Test
variable {T : (ℝ → ℝ) → ℝ} (h : Test T)
include h

theorem sub (f g : ℝ → ℝ) (p : Continuous f) (q : Continuous g) :
    T (fun x => f x - g x) = T f - T g := by
  have t := h.add f (fun x => -1*g x) p (continuous_const.mul q)
  rw [h.scale] at t
  simpa only [neg_one_mul,sub_eq_add_neg] using t

theorem powers (z : ∀ i : ℕ, T (basis i) = 0) (n : ℕ) (k : ℕ) :
    T (fun x => basis 1 x ^ n * basis k x) = 0 := by
  induction n generalizing k with
  | zero => simpa using z k
  | succ n ih =>
    cases k with
    | zero =>
      have g := ih 1
      simpa [basis,pow_succ] using g
    | succ k =>
      have e : (fun x => basis 1 x ^ (n+1) * basis (k+1) x) =
            fun x => (1/2:ℝ) * (basis 1 x ^ n * basis (k+2) x + basis 1 x ^ n * basis k x) := by
        funext x
        have a : basis (k+2) x + basis k x = 2*(basis 1 x * basis (k+1) x) := by
          let t := x*((k+1:ℝ)*(2*π))
          have l : x*((k+2:ℕ)*(2*π)) = t+x*(2*π) := by unfold t;push_cast;ring
          have r : x*(k*(2*π)) = t-x*(2*π) := by unfold t;ring
          simp only [basis,l,r,Nat.cast_one,one_mul,cos_add,cos_sub]
          unfold t
          push_cast
          ring
        rw [← mul_add,a,pow_succ]
        ring
      rw [e,h.scale,h.add _ _ (by fun_prop) (by fun_prop),ih,ih]
      norm_num

theorem poly (z : ∀ i : ℕ, T (basis i) = 0) (p : Polynomial ℝ) :
    T (fun x => p.eval (basis 1 x)) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    simp only [Polynomial.eval_add]
    rw [h.add _ _ (by fun_prop) (by fun_prop),u,v,add_zero]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have b : basis 0 = fun _ => 1 := by funext x; simp [basis]
    have k := h.powers z n 0
    simp only [b,mul_one] at k
    rw [h.scale,k,mul_zero]

theorem zero (z : T (fun _ => 1) = 0) (y : ∀ j, T (tone (freq j)) = 0)
    {f : ℝ → ℝ} (hf : Continuous f) : T f = 0 := by
  have c (i : ℕ) : T (basis i) = 0 := by
    cases i with
    | zero =>
      have b : basis 0 = fun _ => 1 := by funext x; simp [basis]
      rwa [b]
    | succ i => exact y i
  obtain ⟨M,m,w⟩ := h.bound
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨p,e⟩ := approx hf (show 0 < |T f| / (2*M) by positivity)
  have g := w (fun x => p.eval (basis 1 x) - f x) (by fun_prop) _
    (fun x u => (e x u).le)
  rw [h.sub _ _ (by fun_prop) hf,h.poly c,zero_sub,abs_neg] at g
  field_simp at g
  linarith

end Test

end ModularTime.Alarm

