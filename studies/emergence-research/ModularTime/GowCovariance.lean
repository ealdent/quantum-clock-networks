import ModularTime.GowPhase

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

set_option maxHeartbeats 1200000

def I₀ (r : ℝ) := A r^2+B r^2
def J₀ (r : ℝ) := B r^2+D r^2
def L₀ (r : ℝ) := A r^2+C r^2
def K₀ (r : ℝ) := A r*B r+C r*D r
def Q₀ (r : ℝ) := A r^2-B r^2
def R₀ (r : ℝ) := A r*B r
def det (r : ℝ) := A r*D r-B r*C r

def normForm (r u v : ℝ) := J₀ r*u^2+L₀ r*v^2-2*K₀ r*u*v

theorem reconstruct (r a b : ℝ) :
    normForm r (A r*a+C r*b) (B r*a+D r*b) = det r^2*(a^2+b^2) := by
  unfold normForm L₀ J₀ K₀ det
  ring

def residualDet (r : ℝ) :=
    (8053307487225/17592186044416)*r^4 -
    (6087156075/34359738368)*r^2 + 405810405/1073741824

theorem determinant (r : ℝ) :
    det r = 1+r^8*residualDet r := by unfold det A B C D residualDet; ring

def residualI (r : ℝ) :=
    (5765977550025/17592186044416)*r^4 -
    (2640079575/34359738368)*r^2 + 64229445/1073741824
def residualJ (r : ℝ) :=
    (5576942018025/17592186044416)*r^4 -
    (2390032575/34359738368)*r^2 + 42828165/1073741824
def residualL (r : ℝ) :=
    (51893797950225/4398046511104)*r^6 -
    (21004254307575/17592186044416)*r^4 +
    (13179331305/34359738368)*r^2 + 989976645/1073741824
def residualK (r : ℝ) :=
    (17012016407925/8796093022208)*r^6 -
    (1564282125/4294967296)*r^4 +
    (48913515/268435456)*r^2 + 234735/65536
def residualQ (r : ℝ) :=
    (5765977550025/17592186044416)*r^6 -
    (773061975/4294967296)*r^4 +
    (135671445/1073741824)*r^2 - 80145/65536
def residualR (r : ℝ) :=
    (142958121075/1099511627776)*r^6 -
    (578977875/8589934592)*r^4 +
    (3212685/33554432)*r^2 - 4035/16384

theorem seriesI (r : ℝ) :
    I₀ r = 1-r^2/8+27*r^4/128-1125*r^6/1024+r^8*residualI r := by
  unfold I₀ A B residualI; ring
theorem seriesJ (r : ℝ) :
    J₀ r = 1+r^2/8-59*r^4/256+19275*r^6/16384+r^8*residualJ r := by
  unfold J₀ B D residualJ; ring
theorem seriesL (r : ℝ) :
    L₀ r = 1-r^2/8+63*r^4/256-19851*r^6/16384+r^8*residualL r := by
  unfold L₀ A C residualL; ring
theorem seriesK (r : ℝ) :
    K₀ r = 5*r^3/32-489*r^5/1024+r^7*residualK r := by
  unfold K₀ A B C D residualK; ring
theorem seriesQ (r : ℝ) :
    Q₀ r = 1-5*r^2/32+507*r^4/2048+r^6*residualQ r := by
  unfold Q₀ A B residualQ; ring
theorem seriesR (r : ℝ) :
    R₀ r = -r/8+21*r^3/256+r^5*residualR r := by
  unfold R₀ A B residualR; ring

end ModularTime.Gowdy

