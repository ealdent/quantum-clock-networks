import LatticeChartMean
import LatticeChartSmall

/-! # Uniform control of nonlinear functions as the parameter box shrinks -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)

/-- Bounds here always include joint angle and spatial frequencies. -/
def Bounded (F : ℝ → Family E) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝 (0:ℝ), Cost (F t) b

def Small (F : ℝ → Family E) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ t in 𝓝 (0:ℝ), Cost (F t) r

structure Tame (F : ℝ → Family E) : Prop where
  bound : Bounded F
  diff : Small (fun t => F t - F 0)

variable {F G : ℝ → Family E} {f : Family E} {r : ℝ}

theorem Bounded.add (h : Bounded F) (k : Bounded G) : Bounded (fun t => F t + G t) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [h,k] with t ht kt
  exact ht.add kt

theorem Bounded.mul (h : Bounded F) (k : Bounded G) : Bounded (fun t => F t * G t) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨a*b,mul_pos ha hb,?_⟩
  filter_upwards [h,k] with t ht kt
  exact ht.mul kt

theorem Bounded.neg (h : Bounded F) : Bounded (fun t => -F t) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.mono fun _ ht => ht.neg⟩

theorem Bounded.atZero (h : Bounded F) : Bounded (fun _ => F 0) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,Eventually.of_forall fun _ => h.self_of_nhds⟩

theorem Bounded.congr (h : Bounded F) (e : F =ᶠ[𝓝 0] G) : Bounded G := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h,e] with t ht he
  exact he ▸ ht

theorem Small.bound (h : Small F) : Bounded F := ⟨1,zero_lt_one,h _ zero_lt_one⟩

theorem Small.add (h : Small F) (k : Small G) : Small (fun t => F t + G t) := by
  intro a ha
  filter_upwards [h _ (half_pos ha),k _ (half_pos ha)] with t ht kt
  exact (ht.add kt).mono (add_halves _).le

theorem Small.neg (h : Small F) : Small (fun t => -F t) :=
  fun a ha => (h a ha).mono fun _ ht => ht.neg

theorem Small.congr (h : Small F) (e : F =ᶠ[𝓝 0] G) : Small G := by
  intro a ha
  filter_upwards [h a ha,e] with t ht he
  exact he ▸ ht

theorem Small.times (h : Small F) (k : Bounded G) : Small (fun t => F t * G t) := by
  obtain ⟨b,hb,k⟩ := k
  intro a ha
  filter_upwards [h _ (div_pos ha hb),k] with t ht kt
  exact (ht.mul kt).mono (div_mul_cancel₀ _ hb.ne').le

theorem Bounded.times (h : Bounded F) (k : Small G) : Small (fun t => F t * G t) := by
  simpa only [mul_comm] using k.times h

theorem Small.param (h : Bounded F) : Small (fun t => t • F t) := by
  obtain ⟨a,ha,h⟩ := h
  intro b hb
  have hlim : Tendsto (fun t : ℝ => |t| * a) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).abs.mul_const a
  filter_upwards [h,hlim.eventually (gt_mem_nhds hb)] with t ht he
  exact (ht.scale _).mono he.le

theorem Tame.of_small (h : Small F) (e : F 0 = 0) : Tame F :=
  ⟨h.bound,by simpa only [e,sub_zero]⟩

theorem Tame.const (h : Cost f r) : Tame (fun _ => f) := by
  refine ⟨⟨r+1,by linarith [h.nonneg],Eventually.of_forall fun _ => h.mono (by linarith)⟩,?_⟩
  intro b hb
  exact Eventually.of_forall fun _ => by rw [sub_self]; exact Fits.zero.mono hb.le

theorem Tame.fixed {f : R} (h : Trig f) : Tame (fun _ _ => f : ℝ → Family E) := by
  obtain ⟨_,ha⟩ := Cost.fixed (E:=E) h
  exact Tame.const ha

theorem Tame.param (h : Bounded F) : Tame (fun t => t • F t) :=
  Tame.of_small (Small.param h) (zero_smul _ _)

theorem Tame.add (h : Tame F) (k : Tame G) : Tame (fun t s => F t s + G t s) := by
  refine ⟨h.bound.add k.bound, (h.diff.add k.diff).congr ?_⟩
  exact Eventually.of_forall fun t => by change (F t - F 0) + (G t - G 0) = (F t+G t)-(F 0+G 0); abel

theorem Tame.neg (h : Tame F) : Tame (fun t s => -F t s) := by
  refine ⟨h.bound.neg,h.diff.neg.congr ?_⟩
  exact Eventually.of_forall fun t => by change -(F t-F 0) = -F t - -F 0; abel

theorem Tame.sub (h : Tame F) (k : Tame G) : Tame (fun t s => F t s - G t s) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Tame.mul (h : Tame F) (k : Tame G) : Tame (fun t s => F t s * G t s) := by
  refine ⟨h.bound.mul k.bound, ((h.diff.times k.bound).add
    (h.bound.atZero.times k.diff)).congr ?_⟩
  exact Eventually.of_forall fun t => by
    change (F t-F 0)*G t+ F 0*(G t-G 0) = F t*G t - F 0*G 0
    ring

theorem Tame.congr (h : Tame F) (e : F =ᶠ[𝓝 0] G) : Tame G := by
  refine ⟨h.bound.congr e,h.diff.congr ?_⟩
  filter_upwards [e] with t ht
  rw [ht,e.self_of_nhds]

theorem Tame.all {A : ℝ → E → I → R} (h : ∀ i, Tame (fun t s => A t s i)) :
    Tame (fun t s => ∑ i, A t s i) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem Tame.small (h : Tame F) (e : ∀ s, F 0 s = 0) : Small F := by
  have eq : F 0 = 0 := funext e
  simpa only [eq,sub_zero] using h.diff

#print axioms Tame.mul
#print axioms Tame.small
end ADM.Quantum.LatticeChart
