import ModularTime.ChainRead

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {m n k p : ℕ} {f g : ℝ → ℝ}

theorem sine_dense (h : 0 < n) : Dense {t | S n t ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  have p : (0:ℝ) < n := by positivity
  by_cases z : S n x = 0
  · obtain ⟨δ,b,d⟩ := exists_between (lt_min hr (div_pos pi_pos p))
    obtain ⟨dr,dk⟩ := lt_min_iff.mp d
    refine ⟨x+δ,?_,?_⟩
    · rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos b]
      exact dr
    change S n (x+δ) ≠ 0
    intro v
    have w := sin_pos_of_pos_of_lt_pi (mul_pos b p) ((lt_div_iff₀ p).mp dk)
    rw [show δ*(n:ℝ)=n*(x+δ)-n*x by ring,sin_sub] at w
    unfold S at z v
    rw [v,z,zero_mul,mul_zero,sub_zero] at w
    exact (lt_irrefl _ w)
  exact ⟨x,Metric.mem_ball_self hr,z⟩

theorem sine_inter {D : Set ℝ} (a : Dense D) (h : 0 < n) :
    Dense ({t | S n t ≠ 0} ∩ D) :=
  (sine_dense h).inter_of_isOpen_left a (isOpen_ne_fun (scont _) continuous_const)

theorem Signal.neg (z : Signal p n f) : Signal p n (fun t => - f t) := by
  induction z with
  | @begin l j a h b m =>
    convert Signal.begin h b (neg_ne_zero.mpr m) using 1
    funext t
    ring
  | @push l j r y w b a ih =>
    convert Signal.push ih b (-a) using 1
    funext t
    ring

end ModularTime.Harmonics

