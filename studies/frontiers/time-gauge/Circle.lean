import Frontiers.time_gauge.extensions.Detector

/-! Consequences of any common-time fit and of a phase discrepancy
which continues through arbitrarily many turns. Only a nonzero limiting
triple is required of a competing fit. Individual entries may vanish. -/
namespace SizeRead
open Complex Filter Topology
noncomputable section

def fits (f : ℝ → Triple) :=
  ∃ (h : ℝ → ℂ) (T : ℝ → ℝ) (c : Triple), c ≠ 0 ∧
    Tendsto (fun s => turnBy (linearPhase (T s)) (h s • f s)) atTop (𝓝 c)

def score (a : Triple) := probability a hi - probability a mid

theorem score_eq (a : Triple) : score a = (fringe a).re := contrast a

theorem rotated {f : ℝ → Triple} {φ : ℝ → Fin 3 → ℝ} {h : ℝ → ℂ} {c : Triple}
    (hc : c ≠ 0) (lim : Tendsto (fun s => turnBy (φ s) (h s • f s)) atTop (𝓝 c)) :
    Tendsto (fun s => rotor (bend (φ s)) * fringe (f s)) atTop (𝓝 (fringe c)) := by
  refine ((cont_fringe hc).tendsto.comp lim).congr' ?_
  filter_upwards [lim.eventually_ne hc] with s l
  have a : h s ≠ 0 := by
    intro e
    refine l ?_
    funext i
    simp [turnBy,e]
  simp only [Function.comp_apply,shift]
  rw [show fringe (h s • f s) = fringe (f s) from scale _ a]

theorem settles {f : ℝ → Triple} (fit : fits f) :
    ∃ z : ℂ, Tendsto (fun s => fringe (f s)) atTop (𝓝 z) := by
  obtain ⟨h,T,c,hc,l⟩ := fit
  have a := rotated hc l
  have e (s : ℝ) : bend (linearPhase (T s)) = 0 := by norm_num [bend,linearPhase]
  exact ⟨fringe c,by simpa [e,rotor] using a⟩

theorem predicts {f : ℝ → Triple} (fit : fits f) :
    ∃ r : ℝ, Tendsto (fun s => score (f s)) atTop (𝓝 r) := by
  obtain ⟨z,l⟩ := settles fit
  exact ⟨z.re,by simp_rw [score_eq];exact (continuous_re.tendsto _).comp l⟩

/-- Every phase occurs arbitrarily far out, without assuming monotonicity. -/
theorem revisits {t : ℝ → ℝ} (c : ContinuousOn t (Set.Ici 1)) (run : Tendsto t atTop atBot)
    (v : ℝ) : ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ ∀ n, rotor (t (s n)) = rotor v := by
  have step (n : ℕ) : ∃ x : ℝ, (n:ℝ) ≤ x ∧ rotor (t x) = rotor v := by
    let a : ℝ := n+1
    obtain ⟨m,hm⟩ := exists_nat_ge ((v-t a)/(2*Real.pi))
    rw [div_le_iff₀ (by positivity)] at hm
    obtain ⟨b,lo,hi⟩ := ((run.eventually_le_atBot (v-2*Real.pi*m)).and (eventually_ge_atTop a)).exists
    have ca : 1 ≤ a := by simp [a]
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc' hi
      (c.mono fun _ hy => ca.trans hy.1) ⟨lo,by linarith⟩
    refine ⟨x,(by simp [a] : (n:ℝ) ≤ a).trans hx.1,?_⟩
    rw [rotor,e,show I * ((v-2*Real.pi*m : ℝ):ℂ) = I*v-m*(2*Real.pi*I) by push_cast;ring,
      exp_sub,exp_nat_mul_two_pi_mul_I,div_one]
    rfl
  choose s h e using step
  exact ⟨s,tendsto_atTop_mono h tendsto_natCast_atTop_atTop,e⟩

def visits {X : Type} [TopologicalSpace X] (g : ℝ → X) (z : X) :=
  ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => g (s n)) atTop (𝓝 z)

theorem circle {t : ℝ → ℝ} {g : ℝ → ℂ} {z : ℂ}
    (c : ContinuousOn t (Set.Ici 1)) (run : Tendsto t atTop atBot)
    (lim : Tendsto (fun s => rotor (t s) * g s) atTop (𝓝 z))
    {w : ℂ} (same : ‖w‖ = ‖z‖) : visits g w := by
  obtain ⟨s,top,h⟩ := revisits c run (z.arg-w.arg)
  have fix : rotor (-(z.arg-w.arg)) * z = w := by
    have arg (x : ℂ) : (‖x‖:ℂ) * rotor x.arg = x := by
      rw [rotor,mul_comm I,norm_mul_exp_arg_mul_I]
    calc
      _ = rotor (-(z.arg-w.arg)) * ((‖z‖:ℂ) * rotor z.arg) := by rw [arg]
      _ = (‖w‖:ℂ) * rotor w.arg := by rw [same,mul_left_comm,← rotor_add];ring_nf
      _ = w := arg w
  refine ⟨s,top,?_⟩
  have a := (lim.comp top).const_mul (rotor (-(z.arg-w.arg)))
  rw [fix] at a
  refine a.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [h n,← mul_assoc,← rotor_add,neg_add_cancel,rotor,ofReal_zero,mul_zero,exp_zero,one_mul]

theorem radius {t : ℝ → ℝ} {g : ℝ → ℂ} {z : ℂ}
    (lim : Tendsto (fun s => rotor (t s) * g s) atTop (𝓝 z)) :
    Tendsto (fun s => ‖g s‖) atTop (𝓝 ‖z‖) := by
  simpa only [norm_mul,rotor_unit,one_mul] using lim.norm

end
end SizeRead
