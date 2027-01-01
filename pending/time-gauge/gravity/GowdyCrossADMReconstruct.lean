import GowdyCrossADMCharge

/-! # Reconstruction at fixed base value

The criterion uses only the two fields. Both must satisfy their nonlinear
Hamilton equations, and the sum of the two translation momenta must vanish
at a single positive area. No assumption about an existing γ is needed.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real Set
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def PairEvolution (ε L : ℝ) (φ ψ : Field) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ d j, Slice ε L R φ ψ d j ∧ ∀ x, EvolvesAt ε L R φ ψ d j x

/-- Ricci flatness of the scaled metric with a periodic reconstructed field. -/
structure Completion (L : ℝ) (φ ψ γ : Field) : Prop where
  smooth : Smooth2 γ
  periodic : Periodic γ
  vacuum : ∀ z : ℝ × ℝ, 0 < z.1 → ∀ i j,
    ricci (levi (Scale.metric L φ ψ γ) (Scale.inverse L φ ψ γ)) i j z = 0

variable {L R ε s : ℝ} {φ ψ γ δ : Field} {d j : Data}

theorem pair_iff (hε : ε^2 = 1) (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    PairEvolution ε L φ ψ ↔ Waves φ ψ := by
  constructor
  · rintro hw ⟨t,x⟩ ht
    obtain ⟨d,j,h,ha⟩ := hw _ (mul_pos hL ht)
    simpa only [mul_div_cancel_left₀ _ hL.ne'] using
      (h.hamilton_iff hε hL (mul_pos hL ht) hφ.regular hψ.regular x).mp (ha x)
  · intro hw r hr
    have h := slice_data ε hL hr hφ hψ
    exact ⟨_,_,h,fun x => (h.hamilton_iff hε hL hr hφ.regular hψ.regular x).mpr
      (hw (r/L,x) (div_pos hr hL))⟩

theorem Completion.equations (h : Completion L φ ψ γ) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Equations φ ψ γ :=
  (Scale.vacuum_iff hL hφ.regular hψ.regular h.smooth.regular).mp h.vacuum

theorem Completion.isPrimitive (h : Completion L φ ψ γ) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Primitive φ ψ γ :=
  of_equations (h.equations hL hφ hψ) h.smooth.regular

theorem Completion.waves (h : Completion L φ ψ γ) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Waves φ ψ := by
  have he := h.equations hL hφ hψ
  exact fun z hz => ⟨(he z hz).1,(he z hz).2.1⟩

theorem Completion.area (h : Completion L φ ψ γ) (hε : ε^2 = 1) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) : AreaEvolution ε L φ ψ γ :=
  (vacuum_iff_area hε hL hφ hψ h.smooth hf).mp h.vacuum

theorem Completion.difference (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hs : 0 < s)
    (p : ℝ × ℝ) (hp : 0 < p.1) : γ p - δ p = γ (s,0) - δ (s,0) := by
  have he := (h.isPrimitive hL hφ hψ).unique hφ hψ hs p hp
  have he' := (h'.isPrimitive hL hφ hψ).unique hφ hψ hs p hp
  rw [he,he',primitive,primitive]
  ring

theorem Completion.unique (h : Completion L φ ψ γ) (h' : Completion L φ ψ δ)
    (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hs : 0 < s)
    (hc : γ (s,0) = δ (s,0)) : EqOn γ δ halfPlane := by
  intro p hp
  exact sub_eq_zero.mp ((h.difference h' hL hφ hψ hs p hp).trans (sub_eq_zero.mpr hc))

theorem Waves.completion (hw : Waves φ ψ) (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ)
    (hs : 0 < s) (hz : charge φ ψ s = 0) (c : ℝ) :
    Completion L φ ψ (Canonical.primitive φ ψ c s) := by
  have h := hw.primitive hφ hψ hs c
  have hg := h.smooth hφ hψ
  exact ⟨hg,(h.periodic_iff hw hφ hψ hf hh hs).mpr hz,
    (Scale.vacuum_iff hL hφ.regular hψ.regular hg.regular).mpr (h.equations hw)⟩

theorem reconstruction_iff (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ)
    (hs : 0 < s) (c : ℝ) :
    Waves φ ψ ∧ charge φ ψ s = 0 ↔ ∃ γ, Completion L φ ψ γ ∧ γ (s,0) = c := by
  constructor
  · rintro ⟨hw,hz⟩
    exact ⟨_,hw.completion hL hφ hψ hf hh hs hz c,primitive_base _ _ _ _⟩
  · rintro ⟨γ,h,_⟩
    have hw := h.waves hL hφ hψ
    exact ⟨hw,((h.isPrimitive hL hφ hψ).periodic_iff hw hφ hψ hf hh hs).mp h.periodic⟩

theorem Slice.reconstruction (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ)
    (c : ℝ) :
    PairEvolution ε L φ ψ ∧ translation d j = 0 ↔
      ∃ γ, Completion L φ ψ γ ∧ γ (R/L,0) = c := by
  rw [pair_iff hε hL hφ hψ,h.zero_iff hε hL hR hφ hψ hf,
    Canonical.reconstruction_iff hL hφ hψ hf hh (div_pos hR hL) c]

#print axioms PairEvolution
#print axioms Completion
#print axioms pair_iff
#print axioms Completion.equations
#print axioms Completion.isPrimitive
#print axioms Completion.waves
#print axioms Completion.area
#print axioms Completion.difference
#print axioms Completion.unique
#print axioms Waves.completion
#print axioms reconstruction_iff
#print axioms Slice.reconstruction
end ADM.Gowdy.Cross.Canonical
