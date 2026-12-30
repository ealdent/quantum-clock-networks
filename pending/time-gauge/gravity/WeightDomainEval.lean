import WeightDomainBase

/-! # Evaluation at any consistent assignment

Real and imaginary parts of equal waves agree on every configuration.
Consistency therefore defines a complex functional on the actual subspace,
without choosing a preferred polynomial presentation.
-/
noncomputable section
namespace ADM.Quantum.Weight
open Wheeler HJ
open Wheeler.Poly (Uses ev)
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 190000

variable {G K : L → Prop} {r : L → ℝ} (h : Consistent G r)
  {a b : Poly L} {p : Wave}

private theorem unique_value (h : Consistent G r) (x : domain G) :
    ∃! t : ℂ, ∀ a b, Uses G a → Uses G b →
      x.val = Domain.wave region.calculus.value a b → t = (ev r a : ℂ) + Complex.I * ev r b := by
  obtain ⟨a,b,ha,hb,e⟩ := x.property
  refine ⟨(ev r a : ℂ) + Complex.I * ev r b,?_,fun t ht => ht a b ha hb e⟩
  intro c d hc hd e'
  have he := Domain.amp_inj region.calculus.value (congrArg Subtype.val (e.symm.trans e'))
  rw [h ha hc he.1,h hb hd he.2]

private def raw (h : Consistent G r) (x : domain G) : ℂ :=
  (unique_value h x).exists.choose

private theorem raw_rule (h : Consistent G r) (x : domain G)
    (ha : Uses G a) (hb : Uses G b) (e : x.val = Domain.wave region.calculus.value a b) :
    raw h x = (ev r a : ℂ) + Complex.I * ev r b :=
  (unique_value h x).exists.choose_spec a b ha hb e

def evalAt (h : Consistent G r) : ↥(domain G) →ₗ[ℂ] ℂ where
  toFun := raw h
  map_add' x y := by
    obtain ⟨a,b,ha,hb,e⟩ := x.property
    obtain ⟨c,d,hc,hd,f⟩ := y.property
    rw [raw_rule h x ha hb e,raw_rule h y hc hd f,
      raw_rule h (x+y) (a := .add a c) (b := .add b d) ⟨ha,hc⟩ ⟨hb,hd⟩ ?_]
    · exact congrFun (Domain.amp_add (fun _ : Unit => r) a b c d) ()
    · rw [Submodule.coe_add,e,f]
      exact Subtype.ext (Domain.amp_add _ _ _ _ _).symm
  map_smul' s x := by
    obtain ⟨a,b,ha,hb,e⟩ := x.property
    rw [raw_rule h x ha hb e,
      raw_rule h (s • x) (a := Domain.scale1 s a b) (b := Domain.scale2 s a b)
        ⟨⟨trivial,ha⟩,trivial,hb⟩ ⟨⟨trivial,ha⟩,trivial,hb⟩ ?_]
    · exact congrFun (Domain.amp_scale (fun _ : Unit => r) s a b) ()
    · rw [Submodule.coe_smul_of_tower,e]
      exact Subtype.ext (Domain.amp_scale _ _ _ _).symm

theorem evalAt_apply (x : domain G) (ha : Uses G a) (hb : Uses G b)
    (e : x.val = Domain.wave region.calculus.value a b) :
    evalAt h x = (ev r a : ℂ) + Complex.I * ev r b := raw_rule h x ha hb e

theorem evalAt_wave (ha : Uses G a) (hb : Uses G b) :
    evalAt h ⟨Domain.wave region.calculus.value a b,wave_mem ha hb⟩ =
      (ev r a : ℂ) + Complex.I * ev r b := evalAt_apply h _ ha hb rfl

theorem evalAt_seed : evalAt h ⟨seed,seed_mem G⟩ = 1 := by
  simpa using evalAt_wave h (a := .lit 1) (b := .lit 0) trivial trivial

theorem evalAt_atom {a : L} (ha : G a) : evalAt h ⟨atom a,atom_mem ha⟩ = (r a : ℂ) := by
  simpa using evalAt_wave h (a := .atom a) (b := .lit 0) ha trivial

theorem evalAt_mult {a : L} (ha : G a) (hp : p ∈ domain G) :
    evalAt h ⟨mult a p,mult_mem ha hp⟩ = (r a : ℂ) * evalAt h ⟨p,hp⟩ := by
  obtain ⟨b,c,hb,hc,e⟩ := mem_domain.mp hp
  rw [evalAt_apply h ⟨p,hp⟩ hb hc e,
    evalAt_apply h _ (a := .mul (.atom a) b) (b := .mul (.atom a) c)
      ⟨ha,hb⟩ ⟨ha,hc⟩ (by change mult a p = _; rw [e,mult_wave])]
  simp only [Poly.ev_mul,Poly.ev_atom,Complex.ofReal_mul]
  ring

theorem evalAt_restrict (hk : ∀ a, K a → G a) (hp : p ∈ domain K) :
    evalAt (h.restrict hk) ⟨p,hp⟩ = evalAt h ⟨p,domain_mono hk hp⟩ := by
  obtain ⟨a,b,ha,hb,e⟩ := mem_domain.mp hp
  exact (evalAt_apply _ _ ha hb e).trans (evalAt_apply _ _ (ha.weaken hk) (hb.weaken hk) e).symm

#print axioms evalAt
#print axioms evalAt_apply
#print axioms evalAt_wave
#print axioms evalAt_seed
#print axioms evalAt_atom
#print axioms evalAt_mult
#print axioms evalAt_restrict
end ADM.Quantum.Weight
