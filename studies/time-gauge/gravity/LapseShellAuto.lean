import LapseShellPositive

/-! # Low frequency spatial tests force the bound needed at high frequency

The only explicit moment that survives is ∫ ‖v‖²₂ ‖ψ‖² < ∞.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Shift
variable {β : ℝ} (D : Shift u v m β)

include D in
theorem trace_int (h : Position u v) (hp : ∀ z, (m z).Positive) :
    Integrable (fun z => |β| * ((m z).trace * (v z).A 1) * ρ u.ψ.val z) μ := by
  have hi (i : I) : Integrable (fun z => β * (v z).A 1 * (m z).J i i 1 * ρ u.ψ.val z) μ := by
    have hc := (D.formula (N:=cs i) h (.inr ⟨i,.inl rfl⟩) 1 (cs i)).1
    have hs := (D.formula (N:=sn i) h (.inr ⟨i,.inr rfl⟩) 1 (sn i)).1
    refine ((hc.add hs).const_mul (-2:ℝ)).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply,←mul_add,←add_mul,Flux.diagonal_skew]
    ring
  have hh := (integrable_finset_sum (Finset.univ : Finset I)
    (fun i _ => hi i)).abs
  refine hh.congr (Eventually.of_forall fun z => ?_)
  simp only [Flux.trace,←Finset.sum_mul,←Finset.mul_sum,abs_mul,
    abs_of_nonneg (show 0 ≤ ∑ i, (m z).J i i 1 from (hp z).1),abs_of_pos (v z).pos,abs_of_nonneg (show 0 ≤ ρ u.ψ.val z from sq_nonneg _)]
  ring

theorem skew_le {k : Index 3} {i : Fin 3} {N p q : R}
    {b : Flux} {A : Volume} (hb : b.Positive) (ha : A.Positive)
    (hn : N = modes.C i ∨ N = modes.S₁ i) (hp : Study.Mode modes (next k i) p)
    (hq : Study.Mode modes k q) :
    |b.skew A N p q| ≤ 18 * (b.trace * A.A 1) * height k := by
  have ht := height_one k
  have hB := hb.1
  have hA := A.pos
  have hd (r : R) (l : Index 3) (h : Study.Mode modes l r) :
      |b.change N r| ≤ 9 * b.trace * height l := by
    have he := (b.traceBound hb).change_bound hn h
    rwa [Flux.traceBound,abs_of_nonneg hB] at he
  have hp' := hd _ _ hp
  rw [height_next] at hp'
  have hu := mul_le_mul_of_nonneg_left
    (show height k + 1 ≤ 2 * height k by linarith) (show 0 ≤ 9*b.trace by positivity)
  have hl := mul_le_mul (A.cap ha hp) (hd _ _ hq) (abs_nonneg _) hA.le
  have hr := mul_le_mul (hp'.trans hu) (A.cap ha hq) (abs_nonneg _) (by positivity)
  rw [Flux.skew,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hv := mul_nonneg (mul_nonneg hB hA.le) (height_pos k).le
  linarith only [hl,hr,hv]

theorem spatial (h : Position u v) (hv : ∀ z, (v z).Positive) (hm : ∀ z, (m z).Positive)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q, u.form N p q = D.paired N p q) :
    ∃ C, u.Spatial modes 2 C := by
  let f z := |β| * ((m z).trace * (v z).A 1) * ρ u.ψ.val z
  have hi := D.trace_int h hm
  refine ⟨18 * (∫ z, f z ∂μ),?_⟩
  intro k i N hn p q hp hq
  have hN : Study.Pulse modes N := .inr ⟨i,hn⟩
  rw [D.bracket h hN (hh N hN),ward,←integral_const_mul,←Real.norm_eq_abs]
  have hh' : height k ≤ height k^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (height_one k) (by decide : 1 ≤ 2)
  have ht : (∫ z, (18 * height k^2) * f z ∂μ) = 18 * (∫ z, f z ∂μ) * height k^2 := by
    rw [integral_const_mul]; ring
  rw [←ht]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ ρ u.ψ.val z from sq_nonneg _)]
  have hg := (skew_le (hm z) (hv z) hn hp hq).trans
    (mul_le_mul_of_nonneg_left hh' (mul_nonneg (by norm_num) (mul_nonneg (hm z).1 (v z).pos.le)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (show 0 ≤ ρ u.ψ.val z from sq_nonneg _))
    (abs_nonneg β)).trans_eq (by unfold f; ring)

end Shift

theorem obstruction (hx : u.ψ.val ≠ 0) (h : Position u v)
    (hv : ∀ z, (v z).Positive) (hm : ∀ z, (m z).Positive)
    (h₂ : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0) (hk : Position.Symbol κ u v)
    (hl : u.Local modes) {β : ℝ} (D : Shift u v m β)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q, u.form N p q = D.paired N p q) : False := by
  obtain ⟨C,hC⟩ := D.spatial h hv hm hh
  obtain ⟨b,hb,hb'⟩ := h.contact hx hκ hs hk
  obtain ⟨D₀,hD⟩ := h.automatic_back hv
  exact Study.no_fixed (by decide) (by decide) hl hD (h.mass h₂) hb hb' hC

theorem obstruction_real (hx : u.ψ.val ≠ 0) (h : Position u v)
    (hv : ∀ z, (v z).Positive) (hm : ∀ z, (m z).Positive)
    (h₂ : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0) (hk : Position.Symbol κ u v)
    {T : Set u.D} (ht : u.Matches modes T)
    (hr : ∀ N, Study.Pulse modes N → ∀ p,
      u.velocity N p - u.velocity 1 (N*p) ∈ closure (Subtype.val '' T))
    {β : ℝ} (D : Shift u v m β)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q, u.form N p q = D.paired N p q) : False :=
  obstruction hx h hv hm h₂ hs hκ hk
    (u.local_of_mixed modes hs ht (u.separates_of_closure modes hr) h.linear) D hh

end Torus
#print axioms Torus.Shift.trace_int
#print axioms Torus.Shift.spatial
#print axioms Torus.obstruction
#print axioms Torus.obstruction_real
end ADM.LapseShell
