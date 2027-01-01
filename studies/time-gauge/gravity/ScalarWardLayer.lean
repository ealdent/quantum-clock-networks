import ScalarWardLimit

/-!
# An invariant scalar distribution on a diagonal has order at most one

Weight one is the only remaining possible layer. This is a statement on
the scalar linear functional, before using its positivity as a Gram form.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {o i : ι} {q a b : R}

variable {J : Functional ι}

theorem sine_cosine {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Line V)
    (w : ℝ) (x : V) :
    A.rho w c (A.m s x) - A.rho w s (A.m c x) = (1-w) • x := by
  have h : c*c + s*s = 1 := by
    rw [add_comm,← sq,← sq]
    exact circle 0
  have he : A.m (c*c) x + A.m (s*s) x = x := by
    rw [← LinearMap.add_apply,← map_add,h,map_one]
    rfl
  simp only [Line.rho,A.diff,ds,dc,map_add,A.mult,map_neg,
    LinearMap.neg_apply,mul_comm s c]
  calc
    _ = (1-w) • (A.m (c*c) x + A.m (s*s) x) := by module
    _ = _ := by rw [he]

theorem Invariant.lower (h : Invariant o q J) {n : ℕ}
    (hk : (slots o).layer (n+1) ⊓ patch q ≤ LinearMap.ker J)
    (hn : 1 < n) : (slots o).layer n ⊓ patch q ≤ LinearMap.ker J := by
  let w : ι → ℝ := fun _ => 0
  have eq (a : R) (ha : Trig a) x (hx : x ∈ (slots o).layer n ⊓ patch q) :
      J ((slots o).line.rho n a x) = 0 := by
    have hp : InPatch q x := hx.2
    have he := LinearMap.mem_ker.mp (hk ⟨(slots o).error_mem w ha hx.1,hp.error o w n a⟩)
    rw [Slots.error_apply,map_sub,sub_eq_zero] at he
    simp only [w,Finset.sum_const_zero,zero_add] at he
    exact he.symm.trans (h a x hp)
  intro x hx
  have hp : InPatch q x := hx.2
  have h' (v : R) : (slots o).line.m v x ∈ (slots o).layer n ⊓ patch q :=
    ⟨(slots o).coefficient o v hx.1,hp.coef o o v⟩
  have hs := congrArg J (sine_cosine (slots o).line n x)
  rw [map_sub,eq _ .cos _ (h' _),eq _ .sin _ (h' _),map_smul,smul_eq_mul,sub_self] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (sub_ne_zero.mpr
    (show (1:ℝ) < n by exact_mod_cast hn).ne)

theorem Invariant.two (h : Invariant o q J) {n : ℕ}
    (hk : (slots o).layer (n+2) ≤ LinearMap.ker J) :
    (slots o).layer 2 ⊓ patch q ≤ LinearMap.ker J := by
  suffices ∀ m : ℕ, (slots o).layer (m+2) ⊓ patch q ≤ LinearMap.ker J →
      (slots o).layer 2 ⊓ patch q ≤ LinearMap.ker J from this n (inf_le_left.trans hk)
  intro m
  induction m with
  | zero => exact id
  | succ m ih => exact fun h' => ih (h.lower h' (by omega))

#print axioms sine_cosine
#print axioms Invariant.two
end ADM.Quantum.ScalarWard.Depth
