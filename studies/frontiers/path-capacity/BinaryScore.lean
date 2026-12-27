import Frontiers.path_capacity.extensions.RemoteOptimum

/-! Binary readout of a date from a single state. Both effects may be phase sensitive. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

variable {P N F G : CMat (Fin d)}

def value (A P : CMat (Fin d)) : ℝ := (A*P).trace.re

theorem product (p : P.PosSemidef) (f : F.PosSemidef) : 0 ≤ value F P := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp f.nonneg
  have m := (p.mul_mul_conjTranspose_same B).trace_nonneg
  rw [trace_mul_cycle] at m
  exact (Complex.nonneg_iff.mp m).1

theorem contract (h : F.PosSemidef) (k : G.PosSemidef) (e : F+G = 1) :
    (1 - (F-G)*(F-G)).PosSemidef := by
  have c : Commute F G := by
    rw [show G = 1-F by rw [← e];abel]
    exact (Commute.one_right _).sub_right (Commute.refl _)
  have q : (F*G).PosSemidef := (c.mul_nonneg h.nonneg k.nonneg).posSemidef
  have r : (G*F).PosSemidef := (c.symm.mul_nonneg k.nonneg h.nonneg).posSemidef
  have t : 1 - (F-G)*(F-G) = (F*G + G*F) + (F*G + G*F) := by
    calc
      _ = (F+G)*(F+G) - (F-G)*(F-G) := by rw [e,one_mul]
      _ = _ := by noncomm_ring
  rw [t]
  exact (q.add r).add (q.add r)

/-- Two equally likely labels. The receiver has only one signal. -/
def score (P N F G : CMat (Fin d)) : ℝ := (value F P + value G N)/2

theorem bias (p : P.trace = 1) (n : N.trace = 1) (e : F + G = 1) :
    score P N F G = 1/2 + value (F-G) (P-N)/4 := by
  have l := congrArg (fun A => value A P) e
  have r := congrArg (fun A => value A N) e
  simp only [score,value,sub_mul,Matrix.mul_sub,add_mul,one_mul,trace_sub,trace_add,p,n,
    Complex.one_re,Complex.sub_re,Complex.add_re] at *
  linarith

theorem moment_bound (p : P.PosSemidef) (n : N.PosSemidef) (u : P.trace = 1)
    (v : N.trace = 1) (h : F.PosSemidef) (k : G.PosSemidef) (e : F + G = 1) :
    value ((F-G)*(F-G)) (P+N) ≤ 2 := by
  have a := product (p.add n) (contract h k e)
  simp only [value,sub_mul,one_mul,trace_sub,trace_add,u,v,
    Complex.sub_re,Complex.add_re,Complex.one_re] at a
  simp only [value, sub_mul, trace_sub, Complex.sub_re]
  linarith

end
end DateBit
