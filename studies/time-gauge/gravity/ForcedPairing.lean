import ForcedTrigonometry

/-! # Synthesis of kinetic contractions from a finite family of positive lapses -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight Algebraic
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1000000

def Generates (W : Submodule ℂ Wave) (u : Interaction) (Λ : ℝ) (i j : I) :=
  ∀ N, Window i j N → Closed W u Λ N

variable {W : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ} {i j : I}

theorem Generates.one (h : Generates W u Λ i j) : Closed W u Λ 1 :=
  h 1 (Or.inl rfl)

theorem Generates.mixed (h : Generates W u Λ i j)
    {f k : R} (hf : Harmonic i f) (hk : Harmonic j k) : Closed W u Λ (f*k) := by
  by_cases e : f*k = 1
  · rw [e]
    exact h.one
  refine ⟨h.one.one,h.one.product,?_⟩
  intro p hp
  have d := (h _ (Or.inr ⟨f,k,hf,hk,e,rfl⟩)).normal hp
  rw [H_add,H_add,LinearMap.add_apply,LinearMap.add_apply] at d
  exact (W.add_mem_iff_right (W.add_mem (h.one.normal hp) (h.one.normal hp))).mp d

theorem Closed.contraction {N : R} (h : Closed W u Λ N)
    {a b : L} (ha : atom a ∈ W) (hb : atom b ∈ W) :
    atom (γ N a b) ∈ W := by
  have e := h.kinetic (h.product ha hb)
  rw [waveMul_atom,kinetic_product] at e
  exact unscale (by norm_num : (-2:ℂ) ≠ 0) e

def paired (p q : Covectors) (z : Q) : ℝ :=
  Symbol.test integral (p z) (Symbol.A (g z) 1 (q z))

def Realized (W : Submodule ℂ Wave) (p q : Covectors) :=
  ∃ r : Wave, r ∈ W ∧ ∀ z : Q, r.val z = (paired p q z : ℂ)

theorem transfer (m : Metric chart) (a b : R) (p q : Symbol.Field R) :
    Symbol.test integral (a • p) (Symbol.A m 1 (b • q)) =
      Symbol.test integral p (Symbol.A m (a*b) q) := by
  rw [Symbol.A_smul,Symbol.A_lapse m (a*b),Symbol.test,Symbol.test,
    Symbol.contract_swap,Symbol.contract_mul,Symbol.contract_swap,
    Symbol.contract_mul,Symbol.contract_mul,mul_assoc]

theorem paired_finger (u : Interaction) (Λ : ℝ) (a b : R) (z : Q) :
    paired (finger u Λ a) (finger u Λ b) z =
      region.calculus.value z (γ (a*b) (potentialDensity u Λ a) (potentialDensity u Λ b)) := by
  rw [paired,finger,finger,transfer,γ,((normal (Interaction.const 0) 0 (a*b)).sym z).on_atom]
  change _ = pairing (region.mom z _) ((kernel (a*b)).A z (region.mom z _))
  rw [kernel_A,pairing_unpack,unpack_pack]
  rfl

theorem Generates.realize (h : Generates W u Λ i j)
    {a b : R} (ha : Harmonic i a) (hb : Harmonic j b) :
    Realized W (finger u Λ a) (finger u Λ b) := by
  have f : Closed W u Λ a := by
    simpa only [mul_one] using h.mixed ha (show Harmonic j 1 from Or.inl rfl)
  have g : Closed W u Λ b := by
    simpa only [one_mul] using h.mixed (show Harmonic i 1 from Or.inl rfl) hb
  have d : atom (potentialDensity u Λ a) ∈ W := f.potential
  have e : atom (potentialDensity u Λ b) ∈ W := g.potential
  exact ⟨_,(h.mixed ha hb).contraction d e,fun z => by rw [atom_apply,paired_finger]⟩

#print axioms Generates.mixed
#print axioms Closed.contraction
#print axioms transfer
#print axioms paired_finger
#print axioms Generates.realize
end ADM.Quantum.Forced
