import Formal.ClockInterveneMoments

/-! In a globally stationary state, turning both controls by one increment is equivalent to the opposite phase on the uncontrolled register. Any positive event then gives a sum of squared finite signals. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {O : Type}
variable (H K : A → ℝ) (E : B → ℝ) (t : ℝ)
def tone (b : B) := Pulse.wave (-(t*E b))

theorem tone_norm (b : B) : ‖tone E t b‖ = 1 := by
  have e := congrArg norm (Pulse.wave_unit (-(t*E b)))
  change ‖tone E t b * conj (tone E t b)‖ = ‖(1:ℂ)‖ at e
  rw [norm_mul,norm_conj,norm_one] at e
  exact (mul_self_eq_one_iff.mp e).resolve_right (by linarith [norm_nonneg (tone E t b)])

def together (r : Table (A × B)) (n : ℕ) :=
  Pulse.kick (fun x => Pulse.wave ((n:ℝ)*t * (H x.1 + K x.1))) r

theorem common (r : Table (A × B)) (i : Fin m) :
    expose H K t r (i,i) = together H K t r i.val := by
  unfold expose Pulse.operate together
  have h : (fun x : A × B => (Pulse.wave ∘ phase H K t (i,i)) x.1) =
      (fun x => Pulse.wave ((i.val:ℝ)*t*(H x.1 + K x.1))) := by
    funext x
    simp only [Function.comp_apply,phase]
    congr 1
    ring
  rw [h]

theorem shift {r : Table (A × B)}
    (h : Invariant (sumLaw (fun x => H x + K x) E) r) (n : ℕ) :
    together H K t r n = Pulse.kick (fun x => tone E t x.2 ^ n) r := by
  funext x y
  by_cases b : sumLaw (fun u => H u + K u) E x = sumLaw (fun u => H u + K u) E y
  · simp only [sumLaw] at b
    simp only [together,Pulse.kick,tone,← raised,ratio]
    have e := congrArg (fun v => (n:ℝ)*t*v) b
    dsimp only at e
    congr 2
    linarith
  simp only [together,Pulse.kick,h x y b,mul_zero]

variable [Fintype A] [Fintype B]

def chance (r F : Table (A × B)) (n : ℕ) := (weight (together H K t r n) F).re

theorem expansion {r F : Table (A × B)} (s : State r)
    (h : Invariant (sumLaw (fun x => H x + K x) E) r) (p : Positive F) :
    ∃ (I : Type) (_ : Fintype I) (c : I → B → ℂ),
    ∀ n, chance H K t r F n = ∑ i, ‖signal (tone E t) (c i) univ n‖ ^ 2 := by
  have k : Positive (fun x y => F y x) := by
    obtain ⟨J,w,f,l⟩ := p
    refine ⟨J,w,fun x j => conj (f x j),?_⟩
    intro x y
    simp only [l,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨I,j,f,w⟩ := times_pos s.gram k
  let c (i : I) (b : B) := ∑ a, f (a,b) i
  refine ⟨I,j,c,?_⟩
  intro n
  let g (i : I) := signal (tone E t) (c i) univ n
  have a (i : I) : g i = ∑ x : A × B, f x i * tone E t x.2 ^ n := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [g,signal,c,sum_mul]
  have b : weight (together H K t r n) F = ∑ i, g i * conj (g i) := by
    rw [shift H K E _ h,weight]
    simp only [Pulse.kick,mul_assoc,show ∀ x y, r x y * F y x = _ from w,a,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [chance,b,re_sum,mul_conj,normSq_eq_norm_sq,ofReal_re,g]
end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
