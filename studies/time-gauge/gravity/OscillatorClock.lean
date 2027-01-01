import OscillatorUnitary

/-! # Positive-energy clock on the entire polynomial core -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open Axis

def clock (m t : ℝ) := evolve m (t • (1:R))

theorem clock_zero (m : ℝ) (ψ : Space) : clock m 0 ψ = ψ := by
  rw [clock,zero_smul,evolve_zero]

theorem clock_add (m t u : ℝ) (ψ : Space) :
    clock m t (clock m u ψ) = clock m (t+u) ψ := by
  rw [clock,clock,clock,evolve_add,add_smul]

theorem clock_move (m t : ℝ) (ψ ϕ : Space) :
    ⟪clock m t ψ,ϕ⟫_ℂ = ⟪ψ,clock m (-t) ϕ⟫_ℂ := by
  rw [clock,clock,evolve_move,neg_smul]

theorem Layer.generator_eigen {n p} (h : Layer n p) (m : ℝ) :
    generator m 1 p = (m*(n:ℂ)) • p := by
  rw [generator,LinearMap.smul_apply,h.eigen,smul_smul]

theorem Layer.clock_eigen {n p} (h : Layer n p) (m t : ℝ) :
    clock m t (embed p) = Complex.exp ((t:ℂ)*(Complex.I*m*n)) • embed p := by
  have hc (f : R) : cosProfile (m • t • (1:R)) * f = Real.cos (m*t) • f := by
    apply eval_ext
    intro x
    simp only [map_mul,cos_eval,map_smul,smul_eq_mul,map_one,mul_one]
  have hs (f : R) : sinProfile (m • t • (1:R)) * f = Real.sin (m*t) • f := by
    apply eval_ext
    intro x
    simp only [map_mul,sin_eval,map_smul,smul_eq_mul,map_one,mul_one]
  rw [clock,evolve_embed,←map_smul]
  apply congrArg embed
  induction h with
  | const z => rw [spin_lit,Nat.cast_zero,mul_zero,mul_zero,Complex.exp_zero,one_smul]
  | zero n => rw [map_zero,smul_zero]
  | add _ _ ih ik => rw [map_add,ih,ik,smul_add]
  | scale c _ ih => rw [map_smul,ih,smul_comm]
  | @up f n p _ ih =>
    rw [spin_rise,hc,hs,rise_smul,rise_smul,ih,map_smul,Nat.cast_succ,
      show (t:ℂ)*(Complex.I*m*((n:ℂ)+1)) =
        (t:ℂ)*(Complex.I*m*n) + ((m*t:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_add,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    module

theorem Layer.derivative {n p} (h : Layer n p) (m t : ℝ) :
    HasDerivAt (fun s : ℝ => clock m s (embed p))
      (Complex.I • clock m t (embed (generator m 1 p))) t := by
  have he := (((hasDerivAt_id' t).ofReal_comp.mul_const
    (Complex.I*m*n)).cexp).smul_const (embed p)
  simp_rw [h.generator_eigen,map_smul,h.clock_eigen]
  convert he using 1
  rw [Complex.ofReal_one]
  module

theorem clock_core (m t : ℝ) (p : P) :
    HasDerivAt (fun s : ℝ => clock m s (embed p))
      (Complex.I • clock m t (embed (generator m 1 p))) t := by
  obtain ⟨n,x,hx,rfl⟩ := decompose p
  simp only [map_sum,Finset.smul_sum]
  exact HasDerivAt.fun_sum fun i _ => (hx i).derivative m t

theorem clock_strong (m : ℝ) (ψ : Space) : Continuous (fun t => clock m t ψ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine Metric.continuousAt_iff.mpr fun ε he => ?_
  obtain ⟨p,hp⟩ := embed_dense.exists_dist_lt ψ (show 0 < ε/3 by positivity)
  obtain ⟨δ,hd,hu⟩ := Metric.continuousAt_iff.mp (clock_core m t p).continuousAt _
    (show 0 < ε/3 by positivity)
  refine ⟨δ,hd,fun {u} h => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (clock m u (embed p)) (clock m t (embed p)) _)
  simp only [Isometry.dist_eq (LinearIsometryEquiv.isometry _),dist_comm (embed p) ψ]
  have he' := hu h
  change dist (clock m u (embed p)) (clock m t (embed p)) < _ at he'
  linarith

#print axioms Layer.clock_eigen
#print axioms clock_core
#print axioms clock_strong
end ADM.Quantum.HalfFock.Oscillator
