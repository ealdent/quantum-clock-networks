import Frontiers.time_gauge.extensions.Limits

/-! Which common clocks approximate the oscillation? For a *given* test
there is a pure clock with the right populations and the best constant
prediction. A fair shared choice between two clocks works for every test. -/
namespace SizeTest
open Complex Filter Topology SizeRead
noncomputable section

variable {f : ℝ → Triple} {b : Triple} {E : Test} {δ : ℝ}

def clock (T : ℝ → ℝ) (b : Triple) (s : ℝ) := turnBy (linearPhase (-T s)) b

theorem model (T : ℝ → ℝ) (n : b ≠ 0) : fits (clock T b) := by
  refine ⟨fun _ => 1,T,b,n,?_⟩
  have e (s : ℝ) : turnBy (linearPhase (T s)) ((1:ℂ) • clock T b s) = b := by
    funext i
    simp only [one_smul,clock,turnBy,linearPhase,mul_neg,← mul_assoc,rotor_cancel,one_mul]
  simp_rw [e]
  exact tendsto_const_nhds

theorem same_offset {a b : Triple} (p : pop a = pop b) (E : Test) :
    offset E a = offset E b := by simp_rw [baseline,p]

theorem fixed_clock (h : Allowed E) (T : ℝ → ℝ) (b : Triple) (s : ℝ) :
    prob E (clock T b s) = prob E b := by
  rw [clock,separate h,separate h b,same_offset (pop_turn _ _),common]

def tune (θ : ℝ) (b : Triple) := turnBy (fun i => if i = 0 then θ else 0) b

theorem tuned (θ : ℝ) (b : Triple) :
    pop (tune θ b) = pop b ∧ fringe (tune θ b) = rotor θ * fringe b := by
  refine ⟨pop_turn _ _,?_⟩
  rw [tune,shift]
  have h : bend (fun i : Fin 3 => if i = 0 then θ else 0) = θ := by
    simp only [bend,show (2:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 0 by decide,if_false,if_true]
    ring
  rw [h]

theorem tuned_ne (θ : ℝ) (n : b ≠ 0) : tune θ b ≠ 0 := by
  intro h
  refine n (funext fun i => ?_)
  have z := congrFun h i
  simpa [tune,turnBy,rotor] using z

theorem align (z : ℂ) : rotor (-z.arg) * z = (‖z‖:ℂ) := by
  have p : (‖z‖:ℂ) * rotor z.arg = z := by
    rw [rotor,mul_comm I,norm_mul_exp_arg_mul_I]
  calc
    _ = rotor (-z.arg) * ((‖z‖:ℂ) * rotor z.arg) := by rw [p]
    _ = _ := by rw [mul_left_comm,← rotor_add,neg_add_cancel,rotor,ofReal_zero,mul_zero,
                      exp_zero,mul_one]

theorem centre (h : Allowed E) (b : Triple) :
    ∃ θ, prob E (tune θ b) = offset E b := by
  let z := gain E * fringe b
  refine ⟨Real.pi / 2 + -z.arg,?_⟩
  rw [separate h,same_offset (tuned _ _).1,(tuned _ _).2,mul_left_comm,rotor_add,mul_assoc,
    align z,rotor,mul_comm I,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]
  simp

theorem tailored (o : Winding f b) (h : Allowed E) (T : ℝ → ℝ) :
    ∃ c, pop c = pop b ∧ fits (clock T c) ∧
      ∀ δ, late (fun s => prob E (f s)) (fun s => prob E (clock T c s)) δ ↔
        swingSize E b ≤ δ := by
  obtain ⟨θ,a⟩ := centre h b
  refine ⟨tune θ b,(tuned _ _).1,model T (tuned_ne θ o.nz),fun δ => ?_⟩
  simp_rw [fixed_clock h,a]
  rw [exact_error o h tendsto_const_nhds,sub_self,abs_zero,add_zero]

theorem shared (h : Allowed E) (T : ℝ → ℝ) (b : Triple) (s : ℝ) :
    (prob E (clock T b s) + prob E (clock T (tune Real.pi b) s)) / 2 = offset E b := by
  rw [fixed_clock h,fixed_clock h,separate h,separate h,same_offset (tuned _ _).1,
    (tuned _ _).2,rotor,mul_comm I,exp_pi_mul_I,neg_one_mul,mul_neg,neg_re]
  ring

theorem all_lower (o : Winding f b) (y : Test → ℝ → ℝ)
    (limits : ∀ E, Allowed E → ∃ d, Tendsto (y E) atTop (𝓝 d))
    (ok : ∀ E, Allowed E → late (fun s => prob E (f s)) (y E) δ) : best b ≤ δ := by
  obtain ⟨_,a,c,_⟩ := largest b
  obtain ⟨d,v⟩ := limits _ a
  have z := (exact_error o a v).mp (ok _ a)
  rw [c] at z
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans z

theorem all_shared (o : Winding f b) (T : ℝ → ℝ) :
    fits (clock T b) ∧ fits (clock T (tune Real.pi b)) ∧
    ((∀ E, Allowed E → late (fun s => prob E (f s))
      (fun s => (prob E (clock T b s) + prob E (clock T (tune Real.pi b) s)) / 2) δ)
      ↔ best b ≤ δ) := by
  refine ⟨model T o.nz,model T (tuned_ne _ o.nz),?_⟩
  have v (E : Test) (h : Allowed E) :
      late (fun s => prob E (f s))
        (fun s => (prob E (clock T b s) + prob E (clock T (tune Real.pi b) s)) / 2) δ ↔
      swingSize E b ≤ δ := by
    simp_rw [shared h]
    rw [exact_error o h tendsto_const_nhds,sub_self,abs_zero,add_zero]
  obtain ⟨u,a,c,_⟩ := largest b
  exact ⟨fun w => c ▸ (v _ a).mp (w _ a),fun w E h => (v E h).mpr ((u E h).trans w)⟩

end
end SizeTest
