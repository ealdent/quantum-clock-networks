import HJJetLimits

/-! # Nonclosability even when testing every smooth directional jet -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

theorem probe_family (a : R) (p : Wave) : Family (probe a p) 0 :=
  ((Family.fixed p).fast 1).fast a

private theorem kinetic_seed (N a : R) (k : ℕ) :
    gravK N (probe a seed k) =
      (3/4 : ℂ) • mult (smearedVolume ((N*a)*(mode k * mode k))) seed := by
  have e := gravK_mul_atom N (tag a k) (tag 1 k)
  rw [br_apply, gravK_atom, map_zero, sub_zero] at e
  rw [probe, mult_seed, e, mult_seed]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, atom_apply]
  rw [tag, tag, normal, gamma_volume,
    show N * (a * mode k) * (1 * mode k) = N*a * (mode k * mode k) by ring,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_ofNat]
  ring

theorem H_family (u : Interaction) (Λ : ℝ) (N a : R) :
    Family (fun k => H u Λ N (probe a seed k)) (residue N a seed) := by
  have h := (((Family.fixed seed).twice (N*a)).scale (3/4:ℂ)).add
    ((probe_family a seed).times (normal u Λ N).U)
  rw [smul_smul, show (3/4:ℂ) * (1/2) = 3/8 by norm_num, map_zero, add_zero] at h
  simp only [H_base, LinearMap.add_apply, kinetic_seed]
  exact h

theorem probe_jets (a : R) (p : Wave) (ws : List (Fields J)) (z : Q) :
    Tendsto (fun k => (jet (probe a p k) ws).val z) atTop (𝓝 0) := by
  have h := ((probe_family a p).jets ws).limit z
  rw [jet_zero] at h
  exact h

theorem H_jets (u : Interaction) (Λ : ℝ) (N a : R) (ws : List (Fields J)) (z : Q) :
    Tendsto (fun k => (jet (H u Λ N (probe a seed k)) ws).val z)
      atTop (𝓝 ((jet (residue N a seed) ws).val z)) :=
  ((H_family u Λ N a).jets ws).limit z

/-- The zeroth-order test is the empty list. For every longer list
the ordinary one-variable derivative at each step exists by
'iterated_deriv'. No frequency-dependent test direction is used. -/
def JetLimit (F : ℕ → Wave) (p : Wave) : Prop :=
  ∀ ws z, Tendsto (fun k => iterated (F k).val ws z) atTop (𝓝 (iterated p.val ws z))

theorem Family.jetLimit {F : ℕ → Wave} {p : Wave} (h : Family F p) : JetLimit F p := by
  intro ws z
  simp only [← jet_eq_iterated]
  exact (h.jets ws).limit z

theorem jet_obstruction (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0) :
    ∃ (F : ℕ → Wave) (q : Wave), (∀ z, q.val z ≠ 0) ∧
      JetLimit F 0 ∧ JetLimit (fun k => H u Λ N (F k)) q :=
  ⟨probe N seed, residue N N seed, fun z => residue_ne_at hN (by rw [seed_apply]; norm_num),
    (probe_family N seed).jetLimit, (H_family u Λ N N).jetLimit⟩

#print axioms probe_family
#print axioms H_family
#print axioms probe_jets
#print axioms H_jets
#print axioms Family.jetLimit
#print axioms jet_obstruction
end ADM.Quantum.HJ.Oscillation
