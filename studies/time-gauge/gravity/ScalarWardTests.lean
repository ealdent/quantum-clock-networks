import ScalarWardNatural

/-!
# The actual regulated mixed brackets

A single spatial insertion is tested at any location among up to eight
normal letters. The limiting fourth word may be nonzero, but its spatial
covariance is exact, including through each intermediate slot.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000


def operator (X : Drift) : OpNet (fun _ => V) := fun _ => D X
def fault (X : Drift) (f : R) :=
  JetWard.Regulated.comm (operator X) (normal A f) - normal A (act X f)

theorem fault_symm (X : Drift) (f : R) (n : ℕ) (x y : V) :
    ⟪fault X f n x,y⟫_ℝ = ⟪x,fault X f n y⟫_ℝ := by
  change ⟪D X (H n f x)-H n f (D X x)-H n (act X f) x,y⟫_ℝ =
    ⟪x,D X (H n f y)-H n f (D X y)-H n (act X f) y⟫_ℝ
  simp only [inner_sub_left,inner_sub_right]
  linarith only [skew X (H n f x) y,skew X x (H n f y),H_symm n f x (D X y),
    H_symm n f (D X x) y,H_symm n (act X f) x y]

theorem defect_follows (X : Drift) (f : R) (w : List R) (hw : w.length < 4) :
    Follows (w.length+1) (fun n => fault X f n ((A n).word w))
      (residue w.length X f (chief w)) := by
  have h := follows w hw.le
  exact (((h.next hw f).action X).sub ((h.action X).next hw f)).sub
    (h.next hw (act X f))

theorem padded_zero {x : ℕ → V} {j : ℕ} (h : Follows j x 0) (z : List R)
    (hz : j + z.length ≤ 4) : Follows (j+z.length) (fun n => raw A z n (x n)) 0 := by
  induction z with
  | nil => exact h
  | cons g z ih =>
    simp only [List.length_cons,← Nat.add_assoc] at hz ⊢
    have e := (ih (by omega)).next (by omega) g
    rw [map_zero] at e
    exact e

theorem defect_limit (X : Drift) (f : R) (z w : List R) (hn : z.length + w.length ≤ 3) :
    Strong (fun n => raw A z n (fault X f n ((A n).word w))) 0 := by
  have hu := defect_follows X f w (by omega)
  have hx := level w (by omega)
  have hc := clean w (by omega)
  by_cases h : z = []
  · subst z
    by_cases e : w.length = 3
    · rw [e] at hu hx
      rw [final_residue X f hx hc] at hu
      exact hu.full
    exact hu.short (by omega) (by omega)
  obtain ⟨xs,g,he⟩ := show ∃ xs : List R, ∃ g : R, z = xs ++ [g] from
    ⟨_,_,(List.dropLast_append_getLast h).symm⟩
  subst z
  simp only [List.length_append,List.length_cons,List.length_nil] at hn
  have e := hu.next (by omega) g
  rw [next_residue X f g hx (by omega) hc] at e
  have h' := padded_zero e xs (by omega)
  rw [raw_append]
  by_cases he : w.length+1+1+xs.length = 4
  · rw [he] at h'
    exact h'.full
  exact h'.short (by omega) (by omega)

theorem shift_bra (v w : List R) (n : ℕ) (x : V) :
    ⟪(A n).word (v ++ w),x⟫_ℝ = ⟪(A n).word w,raw A v.reverse n x⟫_ℝ := by
  rw [raw_adj A v.reverse n,List.reverse_reverse,raw_word A v w]

theorem test_right (X : Drift) (f : R) (v w : List R)
    (hn : v.length+w.length ≤ 7) (hw : w.length ≤ 3) :
    Tendsto (fun n => ⟪(A n).word v,fault X f n ((A n).word w)⟫_ℝ) atTop (𝓝 0) := by
  let k := v.length-4
  have hk : (v.drop k).length ≤ 4 := by rw [List.length_drop]; unfold k; omega
  have hl : (v.take k).reverse.length + w.length ≤ 3 := by
    rw [List.length_reverse,List.length_take]; unfold k; omega
  obtain ⟨u,hu⟩ := word_limit (v.drop k) hk
  have p := hu.limit.inner (𝕜:=ℝ) (defect_limit X f _ _ hl).limit
  simp_rw [← shift_bra,List.take_append_drop,inner_zero_right] at p
  exact p

theorem mixed_law (X : Drift) (f : R) (v w : List R)
    (hn : v.length+w.length ≤ 7) :
    Tendsto (fun n => ⟪(A n).word v,fault X f n ((A n).word w)⟫_ℝ) atTop (𝓝 0) := by
  by_cases hw : w.length ≤ 3
  · exact test_right X f v w hn hw
  have p := test_right X f w v (by omega) (by omega)
  apply p.congr'
  filter_upwards with n
  rw [← fault_symm X f n ((A n).word w),real_inner_comm]

theorem weak {j : ℕ} (hj : j ≤ 4) : Weak A j := by
  intro X
  refine ⟨operator X,fun _ => skew X,?_,?_⟩
  · intro v w hx hy
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    change Tendsto (fun n => ⟪(A n).word v,D X vac⟫_ℝ) _ _
    simp only [invariant,inner_zero_right]
    exact tendsto_const_nhds
  · exact fun f v w hv _ => mixed_law X f v w (by omega)

#print axioms defect_limit
#print axioms mixed_law
#print axioms weak
end ADM.Quantum.ScalarWard.Four
