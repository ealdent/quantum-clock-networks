import Formal.ClockWallIsometry

/-!
Embed the position wave into the one-wall space with a hidden unit
vector at each position. Measurements at a fixed wall position may
depend on that position and still ignore which color preceded it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (e : (n:ZMod q) ≠ 0)
variable (d : Index n q → ℂ) (v : Program.Wave (graph n) B)

def embed : Wave n q B := assemble (fun c p a => d (a.1,c) * v p a)

include e

omit [Fintype B] [NeZero q] in
theorem embed_at (t : ZMod n) (c : ZMod q) :
    sectionAt (embed d v) (texture t c) = d (t,c) • sectionFor v t := by
  funext x
  exact assembled e (fun b p a => d (a.1,b) * v p a) c x.1 (t,x.2)

omit [Fintype B] in
theorem paint_sum (G : Paint n q → ℝ) (zero : ∀ a, ¬Single a → G a = 0) :
    ∑ a, G a = ∑ t : ZMod n, ∑ c : ZMod q, G (texture t c) := by
  let f (r : Index n q) := texture r.1 r.2
  rw [← Fintype.sum_prod_type' (fun t (c:ZMod q) => G (texture t c))]
  symm
  refine Fintype.sum_of_injective f (fun {_ _} k => texture_inj e k) _ _
    (fun a k => zero a (fun v => k ⟨index a,reconstruct v⟩)) (fun _ => rfl)

variable (unit : Aligned d)
include unit

theorem embed_mass : mass (embed d v) = Program.norm v := by
  rw [embed,assemble_mass e]
  simp only [Program.norm,weight,Complex.normSq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul,show (∑ c, Complex.normSq (d (a.1,c))) = 1 from unit _,one_mul]

variable {Y : Type} [Fintype Y] (M : ZMod n → Probe (Visible n B) Y)
variable (K : Paint n q → Probe (Visible n B) Y)

def observe (M : ZMod n → Probe (Visible n B) Y) (v : Program.Wave (graph n) B) :=
  ∑ t, (M t).event (sectionFor v t)

theorem embed_observable (same : ∀ t c, K (texture t c) = M t) :
    observedBy K (embed d v) = observe M v := by
  rw [observedBy,Intervention.hit,Fintype.sum_prod_type]
  change (∑ a, (K a).event (sectionAt (embed d v) a)) = _
  rw [paint_sum e]
  · refine sum_congr rfl fun t _ => ?_
    simp only [same,embed_at e,Probe.scale,← sum_mul]
    rw [show (∑ c, Complex.normSq (d (t,c))) = 1 from unit _,one_mul]
  intro a z
  have k : sectionAt (embed d v) a = 0 := by
    funext x
    simp [sectionAt,embed,assemble,z]
  simp [k,Probe.event,Intervention.hit]

end ClockNetwork.Wall
