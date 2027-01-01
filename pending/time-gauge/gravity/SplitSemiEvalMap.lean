import SplitSemiBase

/-! # Pointwise tests of products of algebraic operators

The test maps may vary. At a product node the left factor becomes part of
the test applied to the right factor, with no operator norm on the core. -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {κ τ V : Type} [AddCommGroup V] [Module ℂ V]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {l : Filter τ} {F : τ → Family (Addr n κ) (Module.End ℂ V)}
  {G : Addr n κ → Module.End ℂ V} {x : τ → Config n κ} {q : Config n κ} {d : τ → ℝ}
  {p : Config n κ → ℝ} {X : τ → Module.End ℂ V}

/-- On every fixed vector it suffices to test the output with a family of
linear maps which themselves converge pointwise on fixed vectors. -/
theorem Regular.eval_varying (e : Regular l F p X)
    (hF : ∀ i a, (F i).φ a = (x i a:ℂ) • (1 : Module.End ℂ V) + (d i:ℂ) • G a)
    (hx : Tendsto x l (𝓝 q)) (hd : Tendsto d l (𝓝 0))
    {L : τ → V →ₗ[ℂ] H} {L₀ : V →ₗ[ℂ] H}
    (hL : ∀ v, Tendsto (fun i => L i v) l (𝓝 (L₀ v))) (v : V) :
    Tendsto (fun i => L i (X i v)) l (𝓝 ((p q:ℂ) • L₀ v)) := by
  induction e generalizing L L₀ v with
  | scalar r z hz =>
    simpa only [LinearMap.smul_apply,Module.End.one_apply,map_smul] using hz.smul (hL v)
  | field a =>
    have ha : Tendsto (fun i => (x i a:ℂ)) l (𝓝 (q a:ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.mp hx) a)
    have hb : Tendsto (fun i => (d i:ℂ)) l (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp hd
    simpa only [hF,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_add,map_smul,zero_smul,add_zero] using (ha.smul (hL v)).add (hb.smul (hL (G a v)))
  | add _ _ ih ik =>
    simpa only [LinearMap.add_apply,map_add,Complex.ofReal_add,add_smul] using
      (ih hL v).add (ik hL v)
  | @mul p r X Y _ _ ih ik =>
    have h : ∀ w, Tendsto (fun i => ((L i).comp (X i)) w) l
        (𝓝 (((p q:ℂ) • L₀) w)) := fun w => ih hL w
    simpa only [LinearMap.comp_apply,Module.End.mul_apply,LinearMap.smul_apply,
      Complex.ofReal_mul,smul_smul,mul_comm (r q:ℂ) (p q:ℂ)] using ik h v

theorem Regular.eval_map (e : Regular l F p X)
    (hF : ∀ i a, (F i).φ a = (x i a:ℂ) • (1 : Module.End ℂ V) + (d i:ℂ) • G a)
    (hx : Tendsto x l (𝓝 q)) (hd : Tendsto d l (𝓝 0))
    (L : V →ₗ[ℂ] H) (v : V) :
    Tendsto (fun i => L (X i v)) l (𝓝 ((p q:ℂ) • L v)) :=
  e.eval_varying hF hx hd (L:=fun _ => L) (L₀:=L) (fun _ => tendsto_const_nhds) v

#print axioms Regular.eval_varying
#print axioms Regular.eval_map
end ADM.Split.Semi
