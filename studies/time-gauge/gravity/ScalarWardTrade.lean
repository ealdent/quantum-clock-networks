import ScalarWardMoment

/-!
# Trading two active slots simultaneously

The important case is the first pair of a commutator acting after an
arbitrary number of earlier insertions. The tested locality relation
then involves only products of two commutators.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {j : ι} {S : Finset ι}

def barter (o i : ι) (f g : ι → R) : ι → R :=
  Function.update (Function.update f o (g o)) i (g i)

def Trade (o i : ι) (T : Net ι E) : Prop :=
  ∀ f g, Apart (f o) (g o) → Apart (f o) (g i) → Apart (f i) (g o) → Apart (f i) (g i) →
    Tendsto (fun n => ⟪T n f,T n g⟫_ℝ - ⟪T n (barter o i f g),T n (barter o i g f)⟫_ℝ)
      atTop (𝓝 0)

theorem apart_mul {f g : R} (h : Apart f g) (a : R) : Apart (f*a) (g*a) := by
  obtain ⟨u,r,t,ht,hn,hf⟩ := h
  exact ⟨u,r,t,ht,Near.mul hn a,Far.mul hf a⟩

theorem Trade.blocked (h : Trade o i T) (ho : o ∈ S) (hi : i ∈ S) (b : R) (f : ι → R) :
    Trade ⟨o,ho⟩ ⟨i,hi⟩ (block T S b f) := by
  let x : ↥S := ⟨o,ho⟩
  let y : ↥S := ⟨i,hi⟩
  intro g v hxx hxy hyx hyy
  have px (w : ↥S → R) : plug S b f w o = w x * b := plug_mem _ _ _ _ x
  have py (w : ↥S → R) : plug S b f w i = w y * b := plug_mem _ _ _ _ y
  have he := h (plug S b f g) (plug S b f v)
    (by rw [px,px]; exact apart_mul hxx _) (by rw [px,py]; exact apart_mul hxy _)
    (by rw [py,px]; exact apart_mul hyx _) (by rw [py,py]; exact apart_mul hyy _)
  simp only [barter,block_apply,plug_update]
  simpa only [barter,px,py] using he

omit [DecidableEq ι] in
theorem Leg.away (hl : Leg o T) {f : ι → R} (hj : Apart (f o) (f j)) :
    Fades (fun n => T n f) := by
  obtain ⟨b,h₁,h₀⟩ := Commutator.cutoff (Commutator.reverse hj)
  apply hl j b 0 1 le_rfl zero_lt_one
  · intro x hx
    have e := congrArg (eval x) h₀
    rw [map_mul,map_zero] at e
    rw [(mul_eq_zero.mp e).resolve_right hx,abs_zero]
  · intro x hx
    have e : eval x b = 1 := by
      apply mul_right_cancel₀ hx
      rw [← map_mul,h₁,one_mul]
    rw [e,abs_one]

theorem Leg.keep (hl : Leg o T) (hj : j ≠ o) {f : ι → R} {z : R}
    (he : Apart (f o) (f j-z)) :
    Fades (fun n => T n f - T n (Function.update f j z)) := by
  have hv := hl.away (f:=Function.update f j (f j-z)) (j:=j)
    (by rw [Function.update_self,Function.update_of_ne hj.symm]; exact he)
  have heq (n : ℕ) :
      T n (Function.update f j (f j-z)) = T n f - T n (Function.update f j z) := by
    rw [eq_sub_iff_add_eq,← MultilinearMap.map_update_add,sub_add_cancel,Function.update_eq_self]
  simpa only [heq] using hv

#print axioms Trade.blocked
#print axioms Leg.keep
end ADM.Quantum.ScalarWard.Depth
