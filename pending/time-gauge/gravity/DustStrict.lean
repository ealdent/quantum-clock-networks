import DustOrder

/-! # Strict increase of polynomial order at a single lapse

At a stationary point of the potential one cannot insert a direction
of nonzero first derivative. The frozen polynomial coefficient is
continuous along the admissible curves. If it stayed nonzero, the
first derivative of the potential would vanish on those curves near
zero, forcing the Hessian at their origin to vanish as well.
-/
noncomputable section
namespace Wheeler.Calculus
open Poly Domain Filter
open scoped Topology
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  {C : Calculus Q L V P} (d : C.Locality) (n : C.Normal) (hn : n.Differential)
  (hh : ∀ q, ∃ v w, C.pair (C.hessian q n.U v) w ≠ 0)

include d hn in
private theorem step_real (k : ℕ) {F : Poly L} (hf : C.Below k F) :
    C.Below (k+1) (Poly.H n.N n.U F) := by
  have h : C.Below k (kin n.N F) := d.zero_kinetic (d.zero_next hf) hn
  exact ((h.mono d (Nat.le_succ k)).scale (-1)).add (hf.atom_mul d n.U)

include d hn in
theorem Locality.single_step (k : ℕ) {f : Wave C.value} (hf : f ∈ C.layer k) :
    H d n f ∈ C.layer (k+1) := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ f
  rw [d.mem_layer] at hf
  rw [H_wave, d.mem_layer]
  exact ⟨step_real d n hn k hf.1, step_real d n hn k hf.2⟩

include d hn hh in
private theorem reduce_real_single (k : ℕ) {F : Poly L}
    (hf : C.Below (k+1) F) (hH : C.Below (k+1) (Poly.H n.N n.U F)) :
    C.Below k F := by
  have hp := d.potential_below n hn hf hH
  intro q xs len
  obtain ⟨v,w,hw⟩ := hh q
  by_contra h
  have ne : ∀ᶠ t : ℝ in 𝓝 0,
      C.val (C.vary q v t) (C.frozen (C.vary q v t) xs F) ≠ 0 :=
    (C.frozen_chain q v xs F).continuousAt.eventually_ne (by simpa only [C.start] using h)
  have eq : (fun t => C.pair (C.momentum (C.vary q v t) n.U) w) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [ne] with t ht
    by_contra h'
    exact ht (C.lower_order (C.vary q v t) n.U F k w h' (hf _) (hp _) xs len)
  exact hw ((C.dmom q v n.U w).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eq))

include d hn hh in
theorem Locality.single_reduce (k : ℕ) {f : Wave C.value} (hf : f ∈ C.layer (k+1))
    (hH : H d n f ∈ C.layer (k+1)) : f ∈ C.layer k := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ f
  rw [d.mem_layer] at hf ⊢
  rw [H_wave, d.mem_layer] at hH
  exact ⟨reduce_real_single d n hn hh k hf.1 hH.1, reduce_real_single d n hn hh k hf.2 hH.2⟩

include d hn hh in
theorem Locality.single_strict (k : ℕ) {f : Wave C.value}
    (hf : f ∈ C.layer (k+1)) (h : f ∉ C.layer k) :
    H d n f ∈ C.layer (k+2) ∧ H d n f ∉ C.layer (k+1) :=
  ⟨d.single_step n hn (k+1) hf, fun hH => h (d.single_reduce n hn hh k hf hH)⟩

#print axioms Locality.single_step
#print axioms Locality.single_reduce
#print axioms Locality.single_strict
end Wheeler.Calculus
