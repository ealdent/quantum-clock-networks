import HalfDualEliminate

/-!
# Ward identities with one arbitrarily high differential probe

The remaining slots can be different types of smeared observables.
Only their response orders, the identity and the ability to freeze
a single response are used. No continuity of any functional is required.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual.Grid
open TorusSpace
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 1000000

def Off (t : R) (S : Finset ℕ) (m : ℕ) (F : Table) : Prop :=
  ∃ k : ℕ, (mask t S ^ m) (xmul ((chart.d 0 t)^k) F) = 0

theorem Off.mono {t : R} {S : Finset ℕ} {m n : ℕ} {F : Table}
    (h : Off t S m F) (hm : m ≤ n) : Off t S n F := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,power_more hm hk⟩

theorem Off.eventually {t : R} {S : Finset ℕ} {m : ℕ} {F : Table}
    (h : Off t S m F) :
    ∃ k : ℕ, ∀ j ≥ k, (mask t S ^ m) (xmul ((chart.d 0 t)^j) F) = 0 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro j hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,← xmul_comp,Module.End.mul_apply,swap ((mask_xmul t S _).pow_left m),
    hk,LinearMap.map_zero]

theorem finite_threshold {ι : Type} [DecidableEq ι] (A : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ A, ∃ n, ∀ m ≥ n, P i m) : ∃ n, ∀ m ≥ n, ∀ i ∈ A, P i m := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨n,hn⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨m,hm⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨n+m,?_⟩
    intro r hr j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hn r (by omega)
    · exact hm r (by omega) j hj

/-- The first slot admits probes of unbounded order. All other slots need
only a finite shift order for each fixed choice of their coefficients. -/
structure Ward (t : R) (I : Finset ℕ) (α β : Type) where
  base : α → β → Table
  head : α → β → Table
  extra : α → β → ℕ → Table
  same : ∀ a b n, base a b n = base a b 0
  balance : ∀ a b, head a b + ∑ i ∈ I, extra a b i = 0
  bounded : ∀ b, ∃ r : ℕ, ∀ a i, i ∈ I → (side t i ^ r) (extra a b i) = 0
  freeze : ∀ b i, i ∈ I → ∀ n, ∃ b', ∀ a, extra a b i n = base a b' n
  leading : ∀ a, ∃ r : ℕ, ∀ K ≥ r, ∃ c : ℂ, c ≠ 0 ∧ ∃ a', ∀ b,
    (front t ^ (K+1)) (head a' b) = 0 ∧
    (front t ^ K) (head a' b) 0 = (c • xmul ((chart.d 0 t)^K) (base a b)) 0

namespace Ward
variable {t : R} {I : Finset ℕ} {α β : Type} (w : Ward t I α β)

private theorem finish {S : Finset ℕ} {a a' : α} {b : β} {K k m : ℕ} {c : ℂ}
    (hc : c ≠ 0) (hlead : (front t ^ K) (w.head a' b) 0 =
        (c • xmul ((chart.d 0 t)^K) (w.base a b)) 0)
    (e : (mask t S ^ m) ((front t ^ K) (xmul ((chart.d 0 t)^k) (w.head a' b))) = 0) :
    Off t S m (w.base a b) := by
  rw [swap ((front_xmul t _).pow_left K)] at e
  refine ⟨K+k,?_⟩
  rw [pow_add,← xmul_comp,Module.End.mul_apply]
  funext n
  have hs : xmul ((chart.d 0 t)^k) ((front t ^ K) (w.head a' b)) 0 =
      (c • xmul ((chart.d 0 t)^k) (xmul ((chart.d 0 t)^K) (w.base a b))) n := by
    funext x y
    change (front t ^ K) (w.head a' b) 0 _ _ =
      c * w.base a b n ((chart.d 0 t)^K * ((chart.d 0 t)^k * x)) y
    rw [hlead,w.same a b n]
    rfl
  have hz := masks_slice t S m hs
  rw [e,LinearMap.map_smul,Pi.smul_apply] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left hc

private theorem propagate (S : Finset ℕ) (b : β) (r : ℕ)
    (hr : ∀ a i, i ∈ I → (side t i ^ r) (w.extra a b i) = 0)
    (ih : ∀ j ∈ I, j ∉ S → ∀ b', ∃ m, ∀ a, Off t (insert j S) m (w.base a b')) :
    ∃ m, ∀ a, Off t S m (w.base a b) := by
  let A := (I \ S) ×ˢ Finset.range r
  let P (p : ℕ × ℕ) (m : ℕ) := ∀ a, ∃ F : Table, w.extra a b p.1 p.2 = F p.2 ∧
    Off t (insert p.1 S) m F
  have hp : ∀ p ∈ A, ∃ n, ∀ m ≥ n, P p m := by
    rintro ⟨i,n⟩ hi
    obtain ⟨hi,_⟩ := Finset.mem_product.mp hi
    obtain ⟨hi,hs⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨b',hb'⟩ := w.freeze b i hi n
    obtain ⟨m,hm⟩ := ih i hi hs b'
    exact ⟨m,fun _ he a => ⟨w.base a b',hb' a,(hm a).mono he⟩⟩
  obtain ⟨m,hm⟩ := finite_threshold A P hp
  refine ⟨r+m,?_⟩
  intro a
  obtain ⟨d,hd⟩ := w.leading a
  let K := d + (r+m)
  obtain ⟨c,hc,a',ha'⟩ := hd K (Nat.le_add_right _ _)
  let P' (p : ℕ × ℕ) (k : ℕ) :=
    (mask t (insert p.1 S) ^ m) (xmul ((chart.d 0 t)^k) (w.extra a' b p.1)) p.2 = 0
  have hp' : ∀ p ∈ A, ∃ n, ∀ k ≥ n, P' p k := by
    intro p h
    obtain ⟨F,he,hf⟩ := hm m le_rfl p h a'
    obtain ⟨k,hk⟩ := hf.eventually
    refine ⟨k,?_⟩
    intro j hj
    have hx : xmul ((chart.d 0 t)^j) (w.extra a' b p.1) p.2 =
        xmul ((chart.d 0 t)^j) F p.2 := by
      funext x y
      exact congrFun (congrFun he ((chart.d 0 t)^j * x)) y
    unfold P'
    rw [masks_slice t _ m hx,hk j hj]
    rfl
  obtain ⟨k,hk⟩ := finite_threshold A P' hp'

  let v := (chart.d 0 t)^k
  have hr' : ∀ i ∈ I, (side t i ^ r) (xmul v (w.extra a' b i)) = 0 := by
    intro i hi
    rw [swap ((side_xmul t i v).pow_left r),hr a' i hi,LinearMap.map_zero]
  apply w.finish (k:=k) hc (ha' b).2
  apply elimination t S I (Nat.le_add_left (r+m) d)
    (fun j => xmul v (w.extra a' b j)) _ _ hr'
  · intro i hi hs
    apply side_nil t i (r:=r)
    · rw [swap (((side_mask t i (insert i S)).pow_left r).pow_right m),hr' i hi,
        LinearMap.map_zero]
    · intro n hn
      exact hk k le_rfl (i,n)
        (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hs⟩,Finset.mem_range.mpr hn⟩)
  · rw [swap ((front_xmul t _).pow_left _),(ha' b).1,LinearMap.map_zero]
  · have hb := congrArg (xmul v) (w.balance a' b)
    rw [LinearMap.map_add,op_sum,LinearMap.map_zero] at hb
    exact hb

theorem masked (S : Finset ℕ) :
    ∀ b, ∃ m, ∀ a, Off t S m (w.base a b) := by
  induction h : (I \ S).card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro b
    obtain ⟨r,hr⟩ := w.bounded b
    apply w.propagate S b r hr
    intro j hj hs
    apply ih _ _ (insert j S) rfl
    rw [← h]
    apply Finset.card_lt_card
    constructor
    · intro i hi
      obtain ⟨hi,hne⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hi,fun he => hne (Finset.mem_insert_of_mem he)⟩
    · intro he
      have e := Finset.mem_sdiff.mp (he (Finset.mem_sdiff.mpr ⟨hj,hs⟩))
      exact e.2 (Finset.mem_insert_self _ _)

theorem vanish (a : α) (b : β) : ∃ k : ℕ, xmul ((chart.d 0 t)^k) (w.base a b) = 0 := by
  obtain ⟨_,h⟩ := w.masked ∅ b
  obtain ⟨k,hk⟩ := h a
  rw [mask_empty,one_pow,Module.End.one_apply] at hk
  exact ⟨k,hk⟩

#print axioms masked
#print axioms vanish
end Ward
end ADM.Quantum.Half.Dual.Grid
