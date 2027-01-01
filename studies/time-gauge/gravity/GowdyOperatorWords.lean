import GowdyOperatorSite
import GowdyPhysicalFixed

/-!
# Coherent finite excitations form a dense invariant domain
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm Product Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

/-- Coherent labels with finitely many displaced sites. -/
def Modes := {w : ℕ → Label // ∃ N, ∀ i ≥ N, w i = origin}

def rest : Modes := ⟨fun _ => origin,0,fun _ _ => rfl⟩

def pack (w : Modes) : Word Position₂.h :=
  ⟨fun i => coherent (w.val i), by
    obtain ⟨N,hN⟩ := w.property
    exact ⟨N,fun i hi => by dsimp only; rw [hN i hi,coherent_origin]; rfl⟩⟩

def gen (w : Modes) : Sector := ket (pack w)

theorem pack_rest : pack rest = reference Position₂.h :=
  Subtype.ext (funext fun _ => coherent_origin)

theorem gen_rest : gen rest = vacuumKet := by rw [gen,pack_rest]; rfl

theorem gen_inner (w : Modes) : ⟪gen w,gen w⟫_ℂ = 1 := by
  rw [gen,inner_ket _ _ (after_level (pack w)) (after_level (pack w))]
  apply Finset.prod_eq_one
  intro i _
  change ⟪coherent (w.val i),coherent (w.val i)⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,coherent_norm]
  norm_num

theorem gen_induction {P : Sector → Prop} (x : Sector)
    (hc : IsClosed {y | P y}) (hg : ∀ w, P (gen w)) (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (hs : ∀ (c : ℂ) a, P a → P (c • a)) :
    P x := by
  have aux (n : ℕ) (f : Word Position₂.h)
      (ht : ∀ i ≥ n, ∃ z, f.val i = coherent z) : P (ket f) := by
    induction n generalizing f with
    | zero =>
      choose z hz using fun i => ht i (Nat.zero_le i)
      let w : Modes := ⟨fun i => if i < level f then z i else origin,
        level f,fun i hi => if_neg (not_lt.mpr hi)⟩
      have e : f = pack w := by
        apply Subtype.ext
        funext i
        change f.val i = coherent (if i < level f then z i else origin)
        split_ifs with hi
        · exact hz i
        · rw [after_level f i (le_of_not_gt hi),coherent_origin]
          rfl
      rw [e]
      exact hg w
    | succ n ih =>
      have hx (v : H₂) : P (slot f n v) := by
        refine coherent_total.induction (fun y => P (slot f n y))
          (hc.preimage (slot f n).continuous) (by simpa only [map_zero] using h0)
          (fun a b p q => by dsimp only; rw [map_add]; exact ha _ _ p q)
          (fun c a p => by dsimp only; rw [map_smul]; exact hs _ _ p) ?_ v
        intro z
        rw [slot_apply]
        apply ih
        intro i hi
        rcases hi.eq_or_lt with h | h
        · subst i
          exact ⟨z,by simp [fill]⟩
        · simpa only [fill,if_neg h.ne'] using ht i h
      simpa only [slot_self] using hx (f.val n)
  exact Product.induction x hc (fun f => aux (level f) f
    (fun i hi => ⟨origin,by rw [after_level f i hi,coherent_origin]; rfl⟩)) h0 ha hs

def turn (θ : ℕ → ℝ) (w : Modes) : Modes :=
  ⟨fun i => Label.rot (θ i) (w.val i),by
    obtain ⟨N,hN⟩ := w.property
    exact ⟨N,fun i hi => by dsimp only; rw [hN i hi,rot_origin]⟩⟩

theorem rotate_pack (θ : ℕ → ℝ) (w : Modes) :
    Position₂.rotated θ (pack w) = pack (turn θ w) :=
  Subtype.ext (funext fun i => R_coherent (θ i) (w.val i))

theorem rotate_gen (θ : ℕ → ℝ) (w : Modes) : rotate θ (gen w) = gen (turn θ w) := by
  rw [gen,rotate_ket,rotate_pack]
  rfl

theorem rotate_slot (θ : ℕ → ℝ) (f : Word Position₂.h) (i : ℕ) (v : H₂) :
    rotate θ (slot f i v) = slot (Position₂.rotated θ f) i (R (θ i) v) := by
  rw [slot_apply,rotate_ket,slot_apply]
  apply congrArg ket
  apply Subtype.ext
  funext j
  by_cases h : j = i <;> simp [h,Position₂.rotated,fill]

def localAct (F : Form) (c : ℝ) (w : Modes) (i : ℕ) : Sector :=
  slot (pack w) i (siteEnergy F c (w.val i))

theorem rotate_local (F : Form) (c : ℝ) (θ : ℕ → ℝ) (w : Modes) (i : ℕ) :
    rotate θ (localAct F c w i) = localAct F c (turn θ w) i := by
  rw [localAct,rotate_slot,rotate_pack,siteEnergy_rot]
  rfl

theorem local_symmetric (F : Form) (c : ℝ) (w z : Modes) (i : ℕ) :
    ⟪gen w,localAct F c z i⟫_ℂ = ⟪localAct F c w i,gen z⟫_ℂ := by
  have h := inner_fill (pack w) (pack z) i (siteEnergy F c (w.val i)) ((pack z).val i)
  rw [fill_self] at h
  rw [gen,gen,localAct,localAct,slot_apply,slot_apply,inner_fill_right,h]
  exact congrArg (fun a => _ * a) (siteEnergy_symmetric F c (w.val i) (z.val i))

#print axioms gen_rest
#print axioms gen_inner
#print axioms gen_induction
#print axioms rotate_gen
#print axioms rotate_slot
#print axioms rotate_local
#print axioms local_symmetric
end ADM.Gowdy.Operator
