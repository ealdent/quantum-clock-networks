import ModularTime.AreaPhaseFiber
import ModularTime.AreaDateStep

/-! Integrate over oscillator coordinates at one observed radius. The cost uses
the first moment of the conditional energy and retains the coefficient one quarter. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory Filter
open scoped Topology

theorem remove_weights {B R D M : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ R) (hm : 0 ≤ M)
    (h : ∀ b r : ℝ, 0 ≤ b → 0 ≤ r →
      b*r*D ≤ (b+r)*(r*(M*B^2)+b*(M*R^2))) :
    D ≤ M*(B+R)^2 := by
  have ht : Continuous (fun e : ℝ => M*(B+e+(R+e))^2) := by fun_prop
  have hu : D ≤ M*(B+0+(R+0))^2 := by
    apply ge_of_tendsto ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with e he
    have hp : 0 < e := he
    let b := B+e
    let r := R+e
    have h1 : 0 < b := add_pos_of_nonneg_of_pos hb hp
    have h2 : 0 < r := add_pos_of_nonneg_of_pos hr hp
    apply le_of_mul_le_mul_left _ (mul_pos h1 h2)
    refine (h b r h1.le h2.le).trans ?_
    have hi : B^2 ≤ b^2 := pow_le_pow_left₀ hb (le_add_of_nonneg_right hp.le) 2
    have hj : R^2 ≤ r^2 := pow_le_pow_left₀ hr (le_add_of_nonneg_right hp.le) 2
    have hs := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hm) h2.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hm) h1.le)) (add_pos h1 h2).le
    change _ ≤ b*r*(M*(b+r)^2)
    exact hs.trans_eq (by ring)
  simpa only [add_zero] using hu

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℂ E]
   {n : ℕ} {v : α → ℕ → E} {B M : ℝ}

def travel (n : ℕ) (P : Fiber α) (v : α → ℕ → E) (x : α) :=
  difference n (phased (P.f x) (v x))

theorem conditional_speed (P : Fiber α)
    (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hv : ∀ᵐ x ∂P.μ, mass n (v x) = M ∧ v x (n+1)=0)
    (hi : Integrable (fun x => difference n (v x)) P.μ)
    (ho : Integrable (travel n P v) P.μ)
    (hB : (∫ x, difference n (v x) ∂P.μ) ≤ M*B^2) :
    (∫ x, travel n P v x ∂P.μ) ≤ M*(B+P.energy/4)^2 := by
  apply remove_weights hb (div_nonneg P.energy_nonneg (by norm_num)) hm
  intro b r h1 h2
  obtain ⟨ht,hp⟩ := P.moment
  have hu : Integrable (fun x => r*difference n (v x)+ b*M*P.f x^2) P.μ :=
    (hi.const_mul _).add (ht.const_mul _)
  have hw : (∫ x, b*r*travel n P v x ∂P.μ) ≤
      ∫ x, (b+r)*(r*difference n (v x)+ b*M*P.f x^2) ∂P.μ := by
    refine integral_mono_ae (ho.const_mul _) (hu.const_mul _) ?_
    filter_upwards [hv] with x hx
    have hh := step_sum h1 h2 (P.f x) hx.2
    rw [hx.1,mul_right_comm b _ M] at hh
    exact hh
  rw [integral_const_mul,integral_const_mul,integral_add (hi.const_mul _) (ht.const_mul _),
    integral_const_mul,integral_const_mul] at hw
  rw [← mul_assoc b M]
  exact hw.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hB h2)
      (mul_le_mul_of_nonneg_left hp (mul_nonneg h1 hm))) (add_nonneg h1 h2))

end ModularTime.Gowdy.HistoryReader.Date
