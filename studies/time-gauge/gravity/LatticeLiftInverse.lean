import LatticeLiftFrequency

/-! # Surjectivity onto all finite Fourier sources with zero divergence mean -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

theorem solve_trace {f : R} (hf : Trig f) : Solves f 0 := by
  induction hf with
  | one => exact Solves.one
  | wave p hp r =>
    have e := Solves.wave hp 1 0 r
    simpa only [Pi.zero_apply,one_smul,zero_smul] using e
  | add _ _ h k => simpa only [add_zero] using h.add k
  | scale t _ h => simpa only [smul_zero] using h.scale t

def spike (i : I) (f : R) : Vec R := fun j => if j = i then f else 0

theorem mean_sine {p : Lattice} (hp : p ≠ 0) (r : ℝ) : avg (sine p r) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have e := stokes i (cosine p r)
  rw [LatticeTT.d_cosine,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hi))

theorem solve_spike {f : R} (hf : Trig f) (i : I) :
    Solves 0 (spike i (f - avg f • (1:R))) := by
  induction hf with
  | one =>
    rw [avg_one,one_smul,sub_self,show spike i 0 = 0 by funext j; simp [spike]]
    exact Solves.zero
  | wave p hp r =>
    have e := Solves.wave hp 0 (fun j => if j = i then -1 else 0) (r+Real.pi/2)
    rw [zero_smul,LatticeTT.cosine_quarter] at e
    rw [mean_sine hp,zero_smul,sub_zero]
    have hu : (fun j : I => (if j = i then (-1:ℝ) else 0) • -sine p r) = spike i (sine p r) := by
      funext j
      by_cases q : j = i <;> simp [q,spike]
    rwa [hu] at e
  | @add a b _ _ h k =>
    have e : spike i (a+b-avg (a+b) • (1:R)) =
        spike i (a-avg a • (1:R)) + spike i (b-avg b • (1:R)) := by
      funext j
      rw [map_add,add_smul,Pi.add_apply]
      by_cases q : j = i <;> simp [spike,q]
      abel
    rw [e]
    simpa only [zero_add] using h.add k
  | @scale t a _ h =>
    have e : spike i (t • a-avg (t • a) • (1:R)) =
        t • spike i (a-avg a • (1:R)) := by
      funext j
      by_cases q : j = i <;> simp [spike,q,smul_sub,smul_smul]
    rw [e]
    simpa only [smul_zero] using h.scale t

theorem solve_div {b : Vec R} (hb : ∀ i, Trig (b i)) (hz : ∀ i, avg (b i) = 0) :
    Solves 0 b := by
  have h (i : I) : Solves 0 (spike i (b i)) := by
    simpa only [hz,zero_smul,sub_zero] using solve_spike (hb i) i
  have e : b = (spike 0 (b 0) + spike 1 (b 1)) + spike 2 (b 2) := by
    funext i
    fin_cases i <;> simp [spike]
  rw [e]
  simpa only [zero_add] using ((h 0).add (h 1)).add (h 2)

theorem right_inverse {τ : R} {b : Vec R} (ht : Trig τ) (hb : ∀ i, Trig (b i))
    (hz : ∀ i, avg (b i) = 0) : Solves τ b := by
  simpa only [add_zero,zero_add] using (solve_trace ht).add (solve_div hb hz)

#print axioms solve_trace
#print axioms solve_spike
#print axioms right_inverse
end ADM.Quantum.LatticeLift
