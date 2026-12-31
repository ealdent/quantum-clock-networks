import ScalarWardDepth
import JetWardLimitExcitations

/-! # Ordinary scalar-lapse generators and a single balanced disjoint test -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E} {j k : ℕ} {X : Drift} {D : OpNet E}

def change (A : Scheme E) (X : Drift) (f : Fin k → R) : OpNet E :=
  ∑ i, product A (Function.update f i (act X (f i)))

theorem change_cons (A : Scheme E) (X : Drift) (f : Fin (k+1) → R) :
    change A X f = normal A (act X (f 0)) * product A (Fin.tail f) +
      normal A (f 0) * change A X (Fin.tail f) := by
  rw [change,Fin.sum_univ_succ,product_cons,Fin.tail_update_zero,Function.update_self,
    change,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [product_cons,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero _).symm]
  rfl

theorem responds (hm : Tests A j X D) (hk : k ≤ 2*j) (f : Fin k → R) :
    Responds A D j k (product A f) (change A X f) := by
  induction k with
  | zero =>
    refine ⟨product_degree _ _,?_⟩
    rw [product_nil,change,Fin.sum_univ_zero,JetWard.Regulated.comm,
      one_mul,mul_one,sub_self,sub_zero]
    exact silent_zero _ _ _
  | succ k ih =>
    rw [change_cons,product_cons]
    simpa only [Nat.add_comm 1 k] using
      (hm.letter (f 0)).mul (ih (by omega) (Fin.tail f)) (by omega)

theorem along (u g : R) : act (u • axis 0) g = u * d g := by
  rw [act_smul,act,Finset.sum_eq_single 0,axis_at,one_mul]
  · rfl
  · intro j _ hj
    rw [axis_off hj.symm,zero_mul]
  · simp

theorem change_response (A : Scheme E) (f : Fin k → R) (n : ℕ) (u : R) :
    state A (change A (u • axis 0) f) n = response (fun _ => 0) u (plain A k n) f := by
  simp only [change,along,state,Finset.sum_apply,LinearMap.sum_apply,response,
    zero_smul,add_zero,plain_apply]

/-- Only one component of the spatial action is needed at all arities. -/
def AxisTests (A : Scheme E) (j : ℕ) := ∀ u : R, ∃ D, Tests A j (u • axis 0) D

theorem tracks (hs : AxisTests A j) : Tracks 1 (plain A j) := by
  intro h f g _ _
  obtain ⟨_,hd⟩ := hs h
  have ht := hd.cross (responds hd (by omega) f) (responds hd (by omega) g)
  simpa only [change_response,plain_apply] using ht

theorem middle (hd : WeakAt A k k) : Center 0 (plain A (k+1)) := by
  intro f g hfg
  have hh := hd _ _ hfg.disjoint (List.ofFn (Fin.tail f)) (List.ofFn (Fin.tail g))
    List.length_ofFn List.length_ofFn
  apply hh.congr'
  filter_upwards with n
  simp only [plain_word,List.ofFn_succ,Stage.word,Function.update_self,
    Stage.bracket_apply,inner_sub_right,(A n).symm]
  rfl

theorem all_words (hc : WordCap A (k+1)) (hr : Smeared A)
    (hs : AxisTests A (k+1)) (hd : WeakAt A k k)
    (v : List R) (hv : v.length=k+1) : Fades (fun n => (A n).word v) := by
  have ht : Caps (plain A (k+1)) := by
    intro f
    simp only [plain_word]
    exact hc _ List.length_ofFn
  have hq : Regular (plain A (k+1)) := by
    intro n f i x
    exact product_row hr f i x (A n).seed
  have hh (i : ℕ) (f : Fin i → R) (hi : i=k+1) : Fades (fun n => (A n).word (List.ofFn f)) := by
    subst i
    simpa only [plain_word] using vanish ht hq.lower (tracks hs) (middle hd) f
  simpa only [List.ofFn_get] using hh _ v.get hv

theorem bracket_word (hc : WordCap A (k+2)) (hr : Smeared A)
    (hs : AxisTests A (k+2)) (hd : WeakAt A (k+1) (k+1))
    (f g : R) (v : List R) (hv : v.length=k) :
    Fades (fun n => (A n).bracket f g ((A n).word v)) :=
  (all_words hc hr hs hd (f::g::v) (by simp [hv])).sub
    (all_words hc hr hs hd (g::f::v) (by simp [hv]))

theorem shift (hc : WordCap A (k+2)) (hr : Smeared A)
    (hs : Weak A (k+2)) (hd : WeakAt A (k+1) (k+1))
    (f g : R) (v : List R) (hv : v.length=k) {z : ∀ n, E n}
    (he : Fades (fun n => z n - (A n).bracket f g ((A n).word v))) : Fades z := by
  simpa only [sub_add_cancel] using he.add (bracket_word hc hr (fun u => hs (u • axis 0)) hd f g v hv)

#print axioms tracks
#print axioms middle
#print axioms all_words
#print axioms bracket_word
#print axioms shift
end ADM.Quantum.ScalarWard.Depth
