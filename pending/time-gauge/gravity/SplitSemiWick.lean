import SplitSemiBase

/-! # The classical symbol of a Wick polynomial and displaced fields -/

noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {κ A τ : Type} [Ring A] [Algebra ℂ A]
  {l : Filter τ} {F : τ → Family (Addr n κ) A} {d : τ → ℝ}

private theorem regular_fold {β : Type} (S : Finset β)
    {p : β → Config n κ → ℝ} {X : β → τ → A}
    (h : ∀ j, Regular l F (p j) (X j)) :
    Regular l F (fun x => ∑ j ∈ S, p j x) (fun i => ∑ j ∈ S, X j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

private theorem regular_correction (hc : ∀ a b, Tendsto (fun i => (F i).C a b) l (𝓝 0))
    (a : Addr n κ) (s : List (Addr n κ))
    (h : ∀ r : List (Addr n κ), r.length < s.length → Regular l F (fun x => mono x r) (fun i => (F i).W r)) :
    Regular l F (fun _ => 0) (fun i => contract ((F i).C a) (F i).W s) := by
  let X := fun (j : Fin (cuts s).length) (i : τ) =>
    (F i).C a ((cuts s).get j).1 • (F i).W ((cuts s).get j).2
  have hX (j : Fin (cuts s).length) : Regular l F (fun _ => 0) (X j) := by
    have t := h _ (cut_info ((cuts s).get_mem j)).2.1
    have z : Tendsto (fun i => (F i).C a ((cuts s).get j).1) l (𝓝 ((0:ℝ):ℂ)) := by
      rw [Complex.ofReal_zero]
      exact hc _ _
    simpa only [zero_mul] using t.smul z
  simpa only [X,contract,slots_index,Finset.sum_const_zero] using
    regular_fold univ (p:=fun _ _ => 0) (X:=X) hX

/-- Each cross contraction vanishes in the symbol because its coefficient tends to zero. -/
theorem regular_word (hc : ∀ a b, Tendsto (fun i => (F i).C a b) l (𝓝 0))
    (s : List (Addr n κ)) :
    Regular l F (fun x => mono x s) (fun i => (F i).W s) := by
  suffices ∀ m : ℕ, ∀ r : List (Addr n κ), r.length ≤ m →
      Regular l F (fun x => mono x r) (fun i => (F i).W r) from this _ s le_rfl
  intro m
  induction m with
  | zero =>
    intro r hr
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    subst r
    exact Regular.one
  | succ m ih =>
    rintro (_ | ⟨a,r⟩) hr
    · exact Regular.one
    have ht := Nat.le_of_succ_le_succ hr
    have k := regular_correction hc a r fun q hq => ih q (hq.le.trans ht)
    simpa only [mono_cons,Family.W_cons,sub_zero] using
      ((Regular.field a).mul (ih r ht)).sub k

theorem regular_wick (hc : ∀ a b, Tendsto (fun i => (F i).C a b) l (𝓝 0))
    (P : Chart n κ) : Regular l F P.eval (fun i => P.wick (F i)) :=
  regular_fold P.terms (p:=fun j x => P.c j * mono x (P.w j))
    (X:=fun j i => (P.c j:ℂ) • (F i).W (P.w j))
    fun j => (regular_word hc (P.w j)).smul tendsto_const_nhds

/-- Expand about a real classical configuration with fluctuation amplitude d. -/
def displaced (G : Family (Addr n κ) A) (x : Config n κ) (d : ℝ) :
    Family (Addr n κ) A where
  φ a := (x a:ℂ) • (1:A) + (d:ℂ) • G.φ a
  C a b := (d:ℂ)^2 * G.C a b
  ccr a b := by
    rw [←mul_sub,←smul_smul,←G.ccr]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    module

theorem displaced_φ (G : Family (Addr n κ) A) (x : Config n κ) (d : ℝ) (a : Addr n κ) :
    (displaced G x d).φ a = (x a:ℂ) • (1:A) + (d:ℂ) • G.φ a := rfl

theorem displaced_C (G : Family (Addr n κ) A) (x : Config n κ) (d : ℝ)
    (a b : Addr n κ) : (displaced G x d).C a b = (d:ℂ)^2 * G.C a b := rfl

/-- The divided commutator uses h = d² at every index. -/
theorem displaced_rule [DecidableEq κ] {G : Family (Addr n κ) A}
    (hG : CCR (symp n) G) (x : Config n κ) (hd : ∀ i, d i ≠ 0) :
    Rule (fun i => d i ^ 2) (fun i => displaced G x (d i)) := by
  intro a b
  funext i
  rw [lie,Family.ccr,displaced_C,displaced_C,←mul_sub,hG,smul_smul,
    Complex.ofReal_pow,mul_mul_mul_comm,inv_mul_cancel₀,one_mul,←mul_assoc,
    neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hd i))

theorem displaced_limit (G : Family (Addr n κ) A) (x : Config n κ)
    (hd : Tendsto d l (𝓝 0)) (a b : Addr n κ) :
    Tendsto (fun i => (displaced G x (d i)).C a b) l (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp hd
  simpa only [Function.comp_def,displaced_C,Complex.ofReal_zero,
    zero_pow (by decide : 2 ≠ 0),zero_mul] using (h.pow 2).mul_const (G.C a b)

theorem regular_displaced (G : Family (Addr n κ) A) (x : Config n κ)
    (hd : Tendsto d l (𝓝 0)) (P : Chart n κ) :
    Regular l (fun i => displaced G x (d i)) P.eval
      (fun i => P.wick (displaced G x (d i))) :=
  regular_wick (displaced_limit G x hd) P

#print axioms regular_word
#print axioms regular_wick
#print axioms displaced
#print axioms displaced_φ
#print axioms displaced_C
#print axioms displaced_rule
#print axioms displaced_limit
#print axioms regular_displaced

end ADM.Split.Semi
