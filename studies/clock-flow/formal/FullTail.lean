import ClockFlow.PredictionCost

/-! Closed finite-distance law for the clock that optimizes the
asymptotic constant. The same excited data are used at all distances. -/
noncomputable section
namespace ClockFlow.Prediction
open Module Filter Topology
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q a : ℝ}

def tail (a q : ℝ) (n : ℕ) := 2*(1-a)*(q^n)^2/(a+(2-a)*(q^n)^2)

theorem tail_limit (p : 0 < a) (u : 0 < q) (h : q < 1) :
    Tendsto (fun n => tail a q n/(q^n)^2) atTop (𝓝 (2*(1-a)/a)) := by
  have w := ((tendsto_pow_atTop_nhds_zero_of_lt_one u.le h).pow 2).const_mul (2-a)
  have z : Tendsto (fun n : ℕ => a+(2-a)*(q^n)^2) atTop (𝓝 a) := by
    simpa using w.const_add a
  apply ((tendsto_const_nhds (x := 2*(1-a))).div z p.ne').congr'
  filter_upwards with n
  rw [tail,mul_div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  rfl

theorem full_value {H : Mirror E Unit q} (P : Port H Y) (n : ℕ)
    (f : P.faithful n) (d : P.full n) (w : Y)
    (exc : ∀ y, inner ℝ w (P.L n y) = 0)
    (p : 0 < a) (s : a < 1) (g : P.g () = a • w)
    (unit : ‖w‖ = 1) (norm : ‖H.v () 0‖^2 = a*(1-a))
    (mom : ∀ j, inner ℝ (H.v () 0) (H.v () j) = q^j * inner ℝ (H.v () 0) (H.v () 0)) :
    ‖P.B n w‖^2 = tail a q n := by
  let c := (a+(2-a)*(q^n)^2)/(1+(q^n)^2)
  have cp : 0 < c := by
    unfold c
    have : 0 < 2-a := by linarith
    positivity
  have fit := H.exact_fit () n ((H.perfect _).mpr (fun _ j => mom j))
  rw [norm,show (2:ℕ)*n = n*2 by omega,pow_mul] at fit
  have value : c*a-a^2 = (q^n)^2*‖H.best n ()‖^2 := by
    unfold c
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (q^n)^2*x) fit]
  have e := P.optimal n f d (c • w) ()
    (fun y => by rw [real_inner_smul_left,exc,mul_zero])
    (fun j y => by cases j; rw [g,real_inner_smul_left,exc,mul_zero])
    (fun j => by
      change inner ℝ (c • w - P.g ()) (P.g ()) = (q^n)^2*inner ℝ (H.best n ()) (H.best n ())
      rw [g,real_inner_self_eq_norm_sq,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
        real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,unit]
      linarith)
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Port.cost,g,← sub_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,unit,← value] at e
  have b : c*‖P.B n w‖^2 = c-a := by
    apply mul_left_cancel₀ cp.ne'
    linarith
  apply mul_left_cancel₀ cp.ne'
  rw [b]
  unfold c tail
  have : 0 < 2-a := by linarith
  field_simp
  ring

end ClockFlow.Prediction
