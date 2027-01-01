import JetWardLimitExchange

/-! # The second moment of the bracket on arbitrary words -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1800000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

/-- At a single exact depth, only the norms of the commutator outputs
on word vectors are required to be bounded. -/
def Second (A : Scheme E) (k : ℕ) : Prop :=
  ∀ (f g : R) (w : List R), w.length = k →
    Capped (fun n => (A n).bracket f g ((A n).word w))

def Off (A : Scheme E) (k : ℕ) : Prop :=
  ∀ (f g : R), Apart f g → ∀ w : List R, w.length = k →
    Fades (fun n => (A n).bracket f g ((A n).word w))

variable {A : Scheme E} {k : ℕ}

theorem WordCap.second (hc : WordCap A (k+2)) : Second A k := by
  intro f g w hw
  exact (hc (f::g::w) (by simp [hw])).sub (hc (g::f::w) (by simp [hw]))

theorem WeakAt.off (hd : WeakAt A (k+2) k) : Off A k := by
  intro f g hfg w hw
  have h := hd f g hfg.disjoint
  apply Fades.of_sq
  simp only [Stage.bracket_apply,inner_sub_left]
  simpa only [Stage.word,Stage.bracket_apply,sub_zero] using
    (h (f::g::w) w (by simp [hw]) hw).sub (h (g::f::w) w (by simp [hw]) hw)

namespace Ordered

abbrev first (k : ℕ) : Fin (k+2) := 0
abbrev next (k : ℕ) : Fin (k+2) := Fin.succ (0:Fin (k+1))
theorem distinct (k : ℕ) : first k ≠ next k := (Fin.succ_ne_zero _).symm

abbrev out (A : Scheme E) (k : ℕ) : Net (Fin (k+2)) E := exchange A (first k) (next k)
def rest (v : Fin (k+2) → R) : List R := List.ofFn (fun i : Fin k => v i.succ.succ)

theorem rest_length (v : Fin (k+2) → R) : (rest v).length = k := List.length_ofFn

theorem out_apply (A : Scheme E) (n : ℕ) (v : Fin (k+2) → R) :
    out A k n v = (A n).bracket (v (first k)) (v (next k)) ((A n).word (rest v)) := by
  have he (v : Fin (k+2) → R) : List.ofFn v = v (first k) :: v (next k) :: rest v := by
    rw [List.ofFn_succ,List.ofFn_succ]
    rfl
  have ht : rest (v ∘ Equiv.swap (first k) (next k)) = rest v := by
    unfold rest
    apply congrArg List.ofFn
    funext j
    have hj : j.succ.succ ≠ next k := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj]
  rw [out,exchange_word,he,he,ht,Function.comp_apply,Function.comp_apply,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  rfl

def listInput (f g : R) (w : List R) : Fin (w.length+2) → R :=
  Fin.cons (α:=fun _ => R) f (Fin.cons (α:=fun _ => R) g w.get)

theorem out_list (A : Scheme E) (f g : R) (w : List R) (n : ℕ) :
    out A w.length n (listInput f g w) = (A n).bracket f g ((A n).word w) := by
  have h : rest (listInput f g w) = w := by
    simpa only [rest,listInput,Fin.cons_succ] using List.ofFn_get w
  rw [out_apply,h]
  rfl

theorem out_caps (hc : Second A k) : Caps (out A k) := by
  intro f
  simp_rw [out_apply]
  exact hc _ _ _ (rest_length _)

theorem out_contact (hd : Off A k) : Contact (first k) (next k) (out A k) := by
  intro f hf
  unfold Vanish
  simp_rw [out_apply]
  exact hd _ _ hf _ (rest_length _)

/-- The minimal norm-level result. No separate bound on shorter or longer
words, or on the two summands of the bracket, is imposed. -/
theorem strong (hd : Off A k) (hc : Second A k) (hr : Lower (out A k))
    (hs : FullSpatial (out A k)) (f g : R) (w : List R) (hw : w.length = k) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) := by
  subst k
  have hh := vanish (distinct w.length) (out_contact hd) (out_caps hc) hr hs
    (exchange_alt A _ _) (listInput f g w)
  simpa only [out_list] using hh

theorem regulated (hd : WeakAt A (k+2) k) (hc : Second A k)
    (hr : Smeared A) (hs : WeakHD A (k+2)) (f g : R) (w : List R) (hw : w.length = k) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) :=
  strong hd.off hc (exchange_regular hr _ _).lower (exchange_full hs _ _) f g w hw

theorem represented (hd : WeakAt A (k+2) k) (hc : Second A k)
    (hr : Represented A) (f g : R) (w : List R) (hw : w.length = k) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) :=
  regulated hd hc hr.smeared (hr.covariant.weak _) f g w hw

theorem shift (hd : WeakAt A (k+2) k) (hc : Second A k)
    (hr : Smeared A) (hs : WeakHD A (k+2)) (f g : R) (w : List R) (hw : w.length = k)
    {v : ∀ n, E n} (herr : Fades (fun n => v n - (A n).bracket f g ((A n).word w))) :
    Fades v := by
  simpa only [sub_add_cancel] using herr.add (regulated hd hc hr hs f g w hw)

#print axioms strong
#print axioms regulated
#print axioms represented
#print axioms shift
end Ordered
end ADM.Quantum.JetWard.Regulated
