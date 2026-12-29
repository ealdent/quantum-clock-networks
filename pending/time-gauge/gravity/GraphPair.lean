import GraphSymbol

/-! # What survives the limit of a pair of oscillatory integrals -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler ContactOrder
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1050000

theorem shift_family (w : J → L) {F : ℕ → Wave} {p : Wave} (h : Family F p) :
    Family (fun k => Calculus.D (region.shift w) (F k)) (Calculus.D (region.shift w) p) := by
  let A := Calculus.D (region.shift w)
  have e (b : L) (f : R) (q : Wave) : A (mult (region.constant f * b) q) =
      -Complex.I • mult (region.constant f * region.along w b) q +
        mult (region.constant f * b) (A q) := by
    have h' := LinearMap.congr_fun (shift_mult (region.shift w) (weighted b f)) q
    rw [br_apply, LinearMap.smul_apply, shift_along] at h'
    exact sub_eq_iff_eq_add.mp h'
  change Family (fun k => A (F k)) (A p)
  induction h with
  | fixed => exact Family.fixed _
  | add _ _ ha hb => simp only [map_add]; exact ha.add hb
  | scale _ c ha => simp only [map_smul]; exact ha.scale c
  | weight h s b ha =>
    have e' (q : Wave) : A (mult b q) = -Complex.I • mult (region.along w b) q + mult b (A q) := by
      simpa only [map_one,one_mul] using e b 1 q
    simp only [map_smul, e, e', smul_add]
    rw [smul_comm (s.mean:ℂ) (-Complex.I)]
    exact ((h.weight s (region.along w b)).scale (-Complex.I)).add (ha.weight s b)

theorem single_comm (N f : R) (a : L) (p : Wave) :
    Family (fun k => br (gravK N) (mult (weighted a (f * mode k))) p) 0 := by
  refine induct_wave
    (fun p => Family (fun k => br (gravK N) (mult (weighted a (f * mode k))) p) 0)
    ?_ ?_ ?_ ?_ p
  · simp only [gravK_mul]
    exact Family.fixed _
  · intro x y hx hy
    simp only [map_add]
    simpa only [add_zero] using hx.add hy
  · intro c x hx
    simp only [map_smul]
    simpa only [smul_zero] using hx.scale c
  · intro b x hx
    have e (k : ℕ) : br (gravK N) (mult (weighted a (f * mode k))) (mult b x) =
        (-2:ℂ) • mult (weighted (region.along ((kernel N).act (region.momenta b)) a)
          (f * mode k)) x + mult b (br (gravK N) (mult (weighted a (f * mode k))) x) := by
      have h := LinearMap.congr_fun (gravK_double N (weighted a (f * mode k)) b) x
      rw [br_apply, LinearMap.smul_apply] at h
      rw [← gamma_along]
      exact sub_eq_iff_eq_add.mp h
    simp only [e]
    simpa only [smul_zero, map_zero, add_zero] using
      ((weighted_family (Family.fixed x) (region.along ((kernel N).act (region.momenta b)) a) f).scale
        (-2)).add (hx.times b)

theorem action_pair (u : Interaction) (Λ : ℝ) (N : R) (a b : L) (p : Wave) :
    H u Λ N (mult a (mult b p)) =
      (mult b (br (gravK N) (mult a) p) +
        mult a (br (gravK N) (mult b) p + mult b (H u Λ N p))) +
      (-2:ℂ) • mult (γ N a b) p := by
  have e (c : L) : br (H u Λ N) (mult c) = br (gravK N) (mult c) := by
    rw [H_base, br, br, add_mul, mul_add, mult_comm]
    abel
  have j := LinearMap.congr_fun (gravK_double N a b) p
  rw [br_apply, LinearMap.smul_apply] at j
  have t (c : L) (q : Wave) :
      H u Λ N (mult c q) = br (gravK N) (mult c) q + mult c (H u Λ N q) := by
    rw [← e, br_apply, sub_add_cancel]
  rw [t, t, sub_eq_iff_eq_add.mp j, γ]
  abel

def ContactTerm (u : Interaction) (Λ : ℝ) (p : Wave) (T : Q → R → R) : Prop :=
  ∀ f h : R, ∃ F : ℕ → Wave, Family F 0 ∧ ∀ N : R,
    ∃ E : ℕ → Wave, Family E 0 ∧ ∀ k z, (H u Λ N (F k)).val z = (E k).val z +
      (-2:ℂ) * (avg ((h * mode k) * T z (normalSpeed N * (f * mode k))) : ℂ) * p.val z

theorem contact_base (u : Interaction) (Λ : ℝ) (p : Wave) (b : L) :
    ContactTerm u Λ p (ContactOrder.response b) := by
  intro f h
  let F := fun k => weighted metric.v (f*mode k)
  let B := fun k => weighted b (h*mode k)
  refine ⟨fun k => mult (F k) (mult (B k) p),
    weighted_family (weighted_family (Family.fixed p) b h) metric.v f, fun N => ?_⟩
  have h₁ := weighted_family (single_comm N f metric.v p) b h
  have h₂ := weighted_family ((single_comm N h b p).add
    (weighted_family (Family.fixed (H u Λ N p)) b h)) metric.v f
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine ⟨_, h₃, fun k z => ?_⟩
  rw [action_pair, Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mult_apply, gamma_response]
  rw [← mul_assoc (-2:ℂ)]

#print axioms shift_family
#print axioms single_comm
#print axioms action_pair
#print axioms contact_base
end ADM.Quantum.HJ.Oscillation
