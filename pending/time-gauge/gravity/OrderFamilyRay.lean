import OrderFamilySeries

/-! # Measuring the actual decay of the local residuals -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

/-- A linear reading on the sector that factors through specialization.
No topology on the whole wave space is postulated. -/
structure Reading (S : Sector B) where
  value : E → ℂ
  add : ∀ {p q}, p ∈ S.space → q ∈ S.space → value (p+q) = value p + value q
  scale : ∀ b : ℂ, ∀ {p}, p ∈ S.space → value (b • p) = b * value p
  drop : ∀ {p}, p ∈ S.null → value p = 0

def Reading.run (L : Reading S) (p : E) (t : ℝ) := L.value (sweep S.base t p)

theorem Reading.sub (L : Reading S) (u : p ∈ S.space) (v : q ∈ S.space) :
    L.value (p-q) = L.value p - L.value q := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ q,L.add u (S.space.smul_mem _ v),L.scale _ v,
    neg_one_mul,sub_eq_add_neg]

theorem Reading.equal (L : Reading S) (u : p ∈ S.space) (v : q ∈ S.space) (e : p-q ∈ S.null) :
    L.value p = L.value q := sub_eq_zero.mp ((L.sub u v).symm.trans (L.drop e))

theorem Reading.run_sub (L : Reading S) (u : p ∈ S.space) (v : q ∈ S.space) (t : ℝ) :
    L.run (p-q) t = L.run p t - L.run q t := by
  rw [run,run,run,map_sub]
  exact L.sub (S.scale t _ u) (S.scale t _ v)

theorem Block.run (h : Block S n p) (L : Reading S) (t : ℝ) :
    L.run p t = amp n t * L.value p := by
  rw [Reading.run,h.eigen t,L.scale _ h.mem]
  rfl

theorem amp_decay (h : 0 < n) : Tendsto (amp n) atTop (𝓝 0) := by
  have a : (0:ℝ) < n := by exact_mod_cast h
  have b : (-1:ℝ) / 3 * n < 0 := mul_neg_of_neg_of_pos (by norm_num) a
  simpa only [Complex.ofReal_zero] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg b)).ofReal

theorem Small.decay (h : Small S n p) (L : Reading S) (e : k < n) :
    Tendsto (fun t => amp (-k) t * L.run p t) atTop (𝓝 0) := by
  induction h with
  | discard h =>
    simp only [Reading.run,fun t => L.drop (S.sweep_null t _ h),mul_zero]
    exact tendsto_const_nhds
  | @term i p d a =>
    simp only [a.run,←mul_assoc,amp,←char_add]
    simpa only [zero_mul] using (amp_decay (n := -k+i) (by omega)).mul_const (L.value p)
  | add a b u v =>
    simp only [Reading.run,Sector.base,map_add,fun t => L.add (S.scale t _ a.mem) (S.scale t _ b.mem),mul_add]
    simpa only [zero_add] using u.add v

theorem Small.vanish (h : Small S n p) (L : Reading S) (e : 0 < n) :
    Tendsto (L.run p) atTop (𝓝 0) := by
  simpa only [neg_zero,amp,char_const,one_mul] using h.decay L e

theorem Small.coefficient (h : Small S n p) (L : Reading S) :
    ∃ c, Tendsto (fun t => amp (-n) t * L.run p t) atTop (𝓝 c) := by
  obtain ⟨v,hv,e⟩ := h.split
  refine ⟨L.value v,?_⟩
  have u := e.decay L (show n < n+1 by omega)
  simp only [L.run_sub h.mem hv.mem,hv.run,mul_sub,←mul_assoc,amp_cancel,one_mul] at u
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using u.norm)

#print axioms Block.run
#print axioms Small.decay
#print axioms Small.vanish
#print axioms Small.coefficient
end Family
end Order

end ADM.Quantum.Response
