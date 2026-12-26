import ClockFlow.PhaseCut

/-! Rebase a second test on the flat mode left by the first. The
rephasing is diagonal, so it respects every named position. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Complex
open scoped ComplexConjugate
variable {V : Type*} {L : Law V} {e f : Bond V} {d v x y : V → ℂ} {z : ℂ}

def gauge (v : V → ℂ) (L : Law V) : Law V where
  toFun x i := conj (v i) * L (v*x) i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [mul_left_comm]

theorem gauge_apply (v : V → ℂ) (L : Law V) (x : V → ℂ) (i : V) :
    gauge v L x i = conj (v i) * L (v*x) i := rfl

def rephase (e : Bond V) (v : V → ℂ) (h : Flat v) : Bond V :=
  ⟨e.a,e.b,conj (v e.a)*e.g*v e.b,e.ne,
   mul_ne_zero (mul_ne_zero (h e.a).bar.nz e.live) (h e.b).nz⟩

theorem gauge_zero (h : Flat v) : gauge v L x = 0 ↔ L (v*x) = 0 := by
  simp only [funext_iff,gauge_apply,Pi.zero_apply,mul_eq_zero]
  exact forall_congr' fun i => or_iff_right (h i).bar.nz

theorem gauge_flat (h : Flat v) (k : Flat x) :
    Flat (fun i => conj (v i)*x i) := fun i => (h i).bar.prod (k i)

theorem unphase (h : Flat v) (x : V → ℂ) : v*(fun i => conj (v i)*x i) = x := by
  funext i
  simp only [Pi.mul_apply,← mul_assoc,(h i).flip,one_mul]

variable [DecidableEq V]

theorem gauge_twist (h : Flat v) (L : Law V) (e : Bond V) (z : ℂ) :
    gauge v (twist L e z) = twist (gauge v L) (rephase e v h) z := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [gauge_apply,twist_apply,Pi.sub_apply,force,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.mul_apply,rephase,map_mul,starRingEnd_self_apply]
  by_cases a : i=e.a
  · subst i; simp [Pi.single_eq_of_ne e.ne]; ring
  by_cases b : i=e.b
  · subst i; simp [Pi.single_eq_of_ne e.ne.symm]; ring
  simp [Pi.single_eq_of_ne a,Pi.single_eq_of_ne b]

theorem twist_commute (L : Law V) (e f : Bond V) (z t : ℂ) :
    twist (twist L e z) f t = twist (twist L f t) e z := by
  apply LinearMap.ext
  intro x
  simp only [twist_apply,sub_right_comm]

theorem tests_gauge (h : Flat v) (p : Tests L f) :
    Tests (gauge v L) (rephase f v h) := by
  have aux (z : ℂ) (q : Uniform L f z) : Uniform (gauge v L) (rephase f v h) z := by
    obtain ⟨x,t,w⟩ := q
    refine ⟨_,?_,gauge_flat h w⟩
    rw [← gauge_twist,gauge_zero h,unphase h,t]
  exact ⟨aux _ p.1,aux _ p.2⟩

theorem Cut.flat (c : Cut L e d) (u : UnitPhase z) : Flat (fieldOf d z) := by
  intro i
  rw [field_apply]
  rcases c.binary i with v|v
  · simp [v,UnitPhase]
  simpa [v,show 1+(z-1)=z by ring] using u

variable [Fintype V]

theorem pairing_right (x : V → ℂ) (a b : ℂ) (i j : V) :
    pairing x (a • (Pi.single i 1 : V → ℂ) + b • (Pi.single j 1 : V → ℂ)) =
      conj (x i)*a+conj (x j)*b := by
  simp [pairing,Pi.single_apply,mul_add,sum_add_distrib]

theorem pairing_left (x : V → ℂ) (a b : ℂ) (i j : V) :
    pairing (a • (Pi.single i 1 : V → ℂ) + b • (Pi.single j 1 : V → ℂ)) x =
      conj a*x i+conj b*x j := by
  simp [pairing,Pi.single_apply,apply_ite (starRingEnd ℂ),add_mul,sum_add_distrib]

theorem twist_hermitian (h : Hermitian L) (e : Bond V) (z : ℂ) : Hermitian (twist L e z) := by
  intro x y
  have a : ∀ x y w : V → ℂ, pairing x (y-w) = pairing x y - pairing x w := by
    intro x y w; simp [pairing,mul_sub,sum_sub_distrib]
  have b : ∀ x y w : V → ℂ, pairing (x-y) w = pairing x w - pairing y w := by
    intro x y w; simp [pairing,sub_mul,sum_sub_distrib]
  rw [twist_apply,twist_apply,a,b,h,force,force,pairing_right,pairing_left]
  simp only [map_mul,map_sub,map_one,starRingEnd_self_apply]
  ring

omit [DecidableEq V] in
theorem gauge_hermitian (h : Hermitian L) (v : V → ℂ) : Hermitian (gauge v L) := by
  intro x y
  have q := h (v*x) (v*y)
  simp only [pairing,Pi.mul_apply,map_mul] at q
  simpa only [pairing,gauge_apply,map_mul,starRingEnd_self_apply,mul_comm,mul_assoc,mul_left_comm]
    using q

theorem gauge_simple (h : Simple L) (c : Cut L e d) (uz : UnitPhase z) (ne : z ≠ 1) :
    Simple (gauge (fieldOf d z) (twist L e z)) := by
  have p := c.flat uz
  refine ⟨gauge_hermitian (twist_hermitian h.herm e z) _,?_,?_⟩
  · rw [gauge_zero p,mul_one,c.solution h uz]
  intro x t i j
  have a := c.unique h uz ne ((gauge_zero p).mp t)
  have q (k) : x k = (fieldOf d z * x) e.a := by
    apply mul_left_cancel₀ (p k).nz
    rw [mul_comm _ ((fieldOf d z * x) e.a)]
    exact congrFun a k
  exact (q i).trans (q j).symm

end ClockFlow.Bonds
