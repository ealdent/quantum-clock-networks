import ModularTime.GowHyperbola
import ModularTime.GowBit

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
variable {u v : ℝ} {p w : ℕ → ℝ}

theorem difference_limit (a : Spectrum s t p) (b : Spectrum u v w)
    (h : sin (t-s)=0) (g : sin (v-u)=0)
    (r : (s⁻¹)^2-(t⁻¹)^2=(u⁻¹)^2-(v⁻¹)^2)
    (e : c₄ s⁻¹ t⁻¹=c₄ u⁻¹ v⁻¹) :
    Tendsto (fun n => (p n-w n)/(tick n)^6) atTop
      (𝓝 (c₆ s⁻¹ t⁻¹-c₆ u⁻¹ v⁻¹)) := by
  have z := ((a.resonant h).sub (b.resonant g)).add_const (c₆ s⁻¹ t⁻¹-c₆ u⁻¹ v⁻¹)
  rw [sub_zero,zero_add] at z
  refine z.congr (fun n => ?_)
  have f := tick_pos n
  unfold main c₂
  rw [r,e]
  field_simp
  ring

/-- The large-mode exponent is tight even with the direction promised:
two different forward intervals have bit probabilities whose gap is
asymptotic to a nonzero constant times k⁻⁶. -/
theorem sharp :
    ∃ s t u v C : ℝ, 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧ t-s=π ∧ v-u=2*π ∧
      C≠0 ∧ ∀ p w, Spectrum s t p → Spectrum u v w →
        Tendsto (fun n => (bit (p n)-bit (w n))/(tick n)^6) atTop (𝓝 C) := by
  obtain ⟨x,y,z,d,a,b,c,f,i,j,h,g⟩ := Collision.construct
  have l : x ≠ y := by intro e; rw [e,sub_self] at i; exact pi_pos.ne i
  have n : c₆ x y-c₆ z d≠0 := by
    intro r
    obtain ⟨rfl,rfl⟩ := direction a b c f h l g (sub_eq_zero.mp r)
    linarith [pi_pos]
  refine ⟨x⁻¹,y⁻¹,z⁻¹,d⁻¹,exp (-1)*(c₆ x y-c₆ z d),inv_pos.mpr a,inv_pos.mpr b,
    inv_pos.mpr c,inv_pos.mpr f,i,j,mul_ne_zero (exp_pos _).ne' n,?_⟩
  intro p w sp sw
  have v := difference_limit sp sw (by rw [i,sin_pi]) (by rw [j,sin_two_pi])
    (by simpa only [inv_inv] using h) (by simpa only [inv_inv] using g)
  simpa only [inv_inv] using bit_limit sp sw v
end ModularTime.Gowdy

