import Frontiers.time_gauge.extensions.Bands
import Frontiers.time_gauge.extensions.Regimes

/-! One copy cannot reveal the late winding. Its energy levels are distinct.
The phase-insensitive part of every two-copy probability converges as well. -/
namespace SizeTest
open Complex Matrix Finset Filter Topology SizeRead
noncomputable section

def pop (a : Triple) (i : Fin 3) := ‖a i‖^2 / mass a

theorem pop_turn (φ : Fin 3 → ℝ) (a : Triple) :
    pop (turnBy φ a) = pop a := by
  funext i
  simp [pop,mass,turnBy,rotor_unit]

theorem pop_scale {z : ℂ} (n : z ≠ 0) (a : Triple) : pop (z • a) = pop a := by
  have m : mass (z • a) = ‖z‖^2 * mass a := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul]
    ring
  funext i
  rw [pop,pop,m,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  exact mul_div_mul_left _ _ (by positivity)

theorem weights {a : Triple} (n : a ≠ 0) : ∑ i, pop a i = 1 := by
  rw [show (∑ i, pop a i) = mass a / mass a by
    simp [pop,← Finset.sum_div,Fin.sum_univ_succ,mass,add_assoc],div_self (mass_pos n).ne']

variable {f : ℝ → Triple} {b : Triple}

theorem pop_limit {φ : ℝ → Fin 3 → ℝ} {h : ℝ → ℂ}
    (n : b ≠ 0) (l : Tendsto (fun s => turnBy (φ s) (h s • f s)) atTop (𝓝 b)) (i : Fin 3) :
    Tendsto (fun s => pop (f s) i) atTop (𝓝 (pop b i)) := by
  have c : ContinuousAt (fun a => pop a i) b :=
    ((continuous_apply i).norm.pow 2).continuousAt.div cont_mass.continuousAt (mass_pos n).ne'
  refine (c.tendsto.comp l).congr' ?_
  filter_upwards [l.eventually_ne n] with s nonzero
  have hz : h s ≠ 0 := by
    intro e
    refine nonzero ?_
    funext j
    simp [turnBy,e]
  simp only [Function.comp_apply,pop_turn,pop_scale hz]

def single (E : Matrix (Fin 3) (Fin 3) ℂ) (a : Triple) := (star a ⬝ᵥ E *ᵥ a).re / mass a

theorem diagonal {E : Matrix (Fin 3) (Fin 3) ℂ} (diag : ∀ i j, i ≠ j → E i j = 0)
    (a : Triple) : single E a = ∑ i, pop a i * (E i i).re := by
  have r (i : Fin 3) : (E *ᵥ a) i = E i i * a i := by
    exact sum_eq_single_of_mem (f:=fun j => E i j * a j) i (mem_univ i) (fun j _ ne => by
      simp [diag i j ne.symm])
  rw [single,dotProduct,re_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [r,Pi.star_apply,mul_left_comm,star_def,conj_mul',← ofReal_pow,mul_re,ofReal_re,
    ofReal_im,pop]
  ring

theorem one_copy {k q e : ℝ} {u : Triple} (hk : 0 < k) (he : 0 < e)
    (nz : u 0 ≠ 0) (g : growing k q e u f)
    {E : Matrix (Fin 3) (Fin 3) ℂ} (diag : ∀ i j, i ≠ j → E i j = 0) :
    Tendsto (fun s => single E (f s)) atTop (𝓝 (single E (remaining k q e u))) := by
  simp_rw [diagonal diag]
  exact tendsto_finset_sum _ fun i _ =>
    (pop_limit (survives nz) (corrected hk he g) i).mul_const _

def coefficient (E : Test) (i : Pair) :=
  ∑ j, if i = j ∨ i = j.swap then (E i j).re else 0

theorem baseline (E : Test) (a : Triple) :
    offset E a = ∑ i : Pair, pop a i.1 * pop a i.2 * coefficient E i := by
  rw [offset,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [coefficient,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  simp only [baseTerm,joint,norm_mul,pop,mul_pow,div_mul_div_comm,← sq]
  split <;> ring

theorem steadies (E : Test)
    (l : ∀ i, Tendsto (fun s => pop (f s) i) atTop (𝓝 (pop b i))) :
    Tendsto (fun s => offset E (f s)) atTop (𝓝 (offset E b)) := by
  simp_rw [baseline]
  exact tendsto_finset_sum _ fun i _ => ((l i.1).mul (l i.2)).mul_const _

theorem stable {E : Test} (h : Allowed E) (g : fits f) :
    ∃ b, b ≠ 0 ∧ Tendsto (fun s => prob E (f s)) atTop (𝓝 (prob E b)) := by
  obtain ⟨w,T,c,n,l⟩ := g
  have r := rotated n l
  have e (s : ℝ) : bend (linearPhase (T s)) = 0 := by norm_num [bend,linearPhase]
  simp only [e,rotor,ofReal_zero,mul_zero,exp_zero,one_mul] at r
  refine ⟨c,n,?_⟩
  simp_rw [separate h]
  exact (steadies E (pop_limit n l)).add
    ((continuous_re.tendsto _).comp (r.const_mul (gain E)))

end
end SizeTest
