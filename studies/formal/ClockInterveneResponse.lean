import Formal.ClockInterveneAttain

/-! Close the link between the complete Born table and the two Pauli
strings on the nine physical qubits. This includes arbitrary coherent
superpositions of the logical question labels and the two extremizers. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open scoped ComplexConjugate
open StillModel StillModel.Site StillGround Complex Finset

def contrast (f : Labels) := normSq (f false false) - normSq (f true true)

theorem physical_term (f : Labels) (e : Bool) (x : Bits) :
    (dm (encode f) x (reflectBits e x)).re =
      normSq (f (x X₁) (x X₂)) / 128 *
        ((sign (x (source (x D))) * sign (x D && e))).re := by
  have h : dm (encode f) x (reflectBits e x) =
      ((normalizer * f (x X₁) (x X₂)) * conj (normalizer * f (x X₁) (x X₂))) *
        (sign (polynomial x) * sign (polynomial (reflectBits e x))) := by
    simp only [dm,encode,show reflectBits e x X₁ = x X₁ by rfl,
      show reflectBits e x X₂ = x X₂ by rfl,map_mul,sign_real]
    ring
  rw [h,change_sign,Complex.mul_conj,map_mul,normalizer_sq,mul_re,ofReal_re,ofReal_im]
  ring

theorem summed_term (f : Labels) (e : Bool) :
    (∑ x, dm (encode f) x (reflectBits e x)).re =
      ∑ a, ∑ b, normSq (f a b) * ((sign a).re + (sign b * sign e).re)/2 := by
  let u (a b : Bool) := normSq (f a b) * ((sign a).re + (sign b * sign e).re) / 128
  let p (x : Bits) := (dm (encode f) x (reflectBits e x)).re
  have pair (x : Bits) : p x + p (StillGround.flip D x) = u (x X₁) (x X₂) := by
    simp only [p,physical_term]
    cases h : x D <;> simp [u,h,source,StillGround.flip,sign] <;> ring
  have t := congrArg (fun g : Bits → ℝ => ∑ x, g x) (funext pair)
  dsimp only at t
  rw [sum_add_distrib, counts u,
    show (∑ x, p (StillGround.flip D x)) = ∑ x, p x from
      Equiv.sum_comp (switchEquiv D) p] at t
  rw [Complex.re_sum]
  change (∑ x, p x) = _
  simp only [u, div_eq_mul_inv, ← sum_mul] at t ⊢
  linarith

theorem physical_rate (i j : Bool) (f : Labels) (n : size f = 1) :
    (born (dm (trial i j f)) (accept i j)).re = (1 + contrast f)/2 := by
  have t := dm_trace (trial_size n i j)
  unfold normalized at t
  rw [parity_rate,t,trial,drive_labels]
  have a : (sign i * (∑ x, dm (encode (push i j f)) x (reflectBits (i ^^ j) x))).re =
      contrast f := by
    rw [mul_re,summed_term]
    cases i <;> cases j <;> simp [contrast,push,sign] <;> ring
  rw [div_eq_mul_inv,show (2:ℂ)⁻¹ = (↑((2:ℝ)⁻¹) : ℂ) by push_cast; rfl,
    mul_re,ofReal_re,ofReal_im,add_re,one_re,a]
  ring

theorem scored_table (i j z : Bool) (f : Labels) (r s : ℝ) :
    StillLimit.mass (table f r s) i j false z (ask i j) = (size f + contrast f)/2 := by
  rw [event_weights]
  cases i <;> cases j <;>
    simp [target,StillLimit.mass,OrderEcho.probability,OrderEcho.route,
      OrderEcho.firstLab,OrderEcho.secondLab,OrderEcho.effect,OrderEcho.sign,ask,
      size,contrast,push] <;> ring

theorem physical_table (i j z : Bool) (f : Labels) (n : size f = 1) (r s : ℝ) :
    StillLimit.mass (table f r s) i j false z (ask i j) =
      (born (dm (trial i j f)) (accept i j)).re := by
  rw [physical_rate i j f n,scored_table,n]

theorem ready_changes (i j : Bool) : ¬ Stationary (dm (trial i j ready)) := by
  intro h
  have a := physical_rate i j ready ready_size
  rw [stationary_half h (dm_trace (trial_size ready_size i j))] at a
  norm_num [contrast,ready] at a

/-- The exact minimax TV radius on this apparatus. The lower bound even
allows arbitrary stationary outputs outside the logical two-bit encoding. -/
theorem best_radius {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∀ i j, Stationary (dm (trial i j tied)) ∧ normalized (dm (trial i j tied))) ∧
    StillLimit.Within (table tied r s) (target r s) (1/2) ∧
    ∀ (P : OrderLink.Law) (ρ : Kernel) (i j z : Bool) (ε : ℝ),
      Stationary ρ → normalized ρ →
      StillLimit.mass P i j false z (ask i j) = (born ρ (accept i j)).re →
      StillLimit.Within P (target r s) ε → 1/2 ≤ ε :=
  ⟨tied_stationary,(sharp_table hr hr' hs hs').1, fun _ _ i j z _ h n read near =>
    table_floor _ _ _ near i j z h n read⟩

end ClockNetwork.Intervene.Relay
