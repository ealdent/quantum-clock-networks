import SplitSqueezeBase

/-! # Exact response of the two parts of the normal to momentum rescaling -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {r : ℝ} {x : Cell n} {a b : ℝ} {e f : E}
def Scales (x : Cell n) (r : ℝ) (e : E) (c : ℝ) :=
  Fits x (fun l => mono (weight r) l = c) e

theorem Scales.mul (h : Scales x r e a) (k : Scales x r f b) :
    Scales x r (.mul e f) (a*b) :=
  Fits.mul h k fun l m hl hm => by
    rw [←hl,←hm,mono,List.map_append,List.prod_append]
    rfl

theorem Scales.pair {A B : Tensor E} (h : ∀ i j, Scales x r (A i j) a)
    (k : ∀ i j, Scales x r (B i j) b) : Scales x r (pairE A B) (a*b) :=
  Fits.total fun i => Fits.total fun j => (h i j).mul (k i j)

theorem mono_cold (l : List (Addr n Slot)) (p : cold l) (r : ℝ) : mono (weight r) l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mono_cons,weight,p a List.mem_cons_self,if_neg (by decide),one_mul]
    exact ih (fun b h => p b (List.mem_cons_of_mem _ h))

theorem scalesK (x : Cell n) (r : ℝ) : Scales x r kinetic (r^2) := by
  have h : Scales x r deltaE 1 := (fit_delta x).mono fun l p => mono_cold l p.q r
  have g (i j : I) : Scales x r (q i j) 1 := (fit_q x i j).mono fun l p => mono_cold l p.q r
  have m (i j : I) : Scales x r (p i j) r := by
    refine (fit_p x i j).mono ?_
    rintro _ ⟨a,rfl,ha,_⟩
    simp [mono,weight,ha]

  have lo (i j : I) : Scales x r (loweredE i j) (1*(1*r)) :=
    Fits.total fun k => (g i k).mul (show Scales x r _ (1*r) from
      Fits.total fun l => (g j l).mul (m k l))
  have t := Scales.pair g m
  have p1 := Scales.pair m lo
  have p2 := (t.mul t)
  simp only [one_mul] at p1 p2
  have c : Scales x r _ (r*r) := Fits.sub p1 (Fits.coeff_left (half R) p2)
  rw [kinetic]
  simpa only [one_mul,pow_two] using (h.mul h).mul c

theorem scalesV (x : Cell n) (r : ℝ) : Scales x r potential 1 :=
  (potential_cold x).mono fun l p => mono_cold l p r

theorem scaled_grid (d r : ℝ) (e : E) (c : ℝ) (h : ∀ x : Cell n, Scales x r e c) :
    (grid n e).wick (system n d r) =
      (c:ℂ) • (grid n e).wick (Semi.displaced (Fock n) (diagStep n) d) :=
  stretch_wick _ _ (Block.On.scale _ (Block.on_collect _ fun x _ => h x))

#print axioms Scales.mul
#print axioms Scales.pair
#print axioms mono_cold
#print axioms scalesK
#print axioms scalesV
#print axioms scaled_grid

end ADM.Split.Squeeze
