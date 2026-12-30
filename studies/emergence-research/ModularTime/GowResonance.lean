import ModularTime.GowCovariance

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

set_option maxHeartbeats 2000000

def c₂ (x y : ℝ) := (x^2-y^2)/8
def c₄ (x y : ℝ) := (-59*x^4+10*x^3*y-5*x^2*y^2+54*y^4)/256
def c₆ (x y : ℝ) := (19275*x^6-1956*x^5*y+594*x^4*y^2-420*x^3*y^3+
    507*x^2*y^4-18000*y^6)/16384

def main (x y h : ℝ) := 1+h^2*c₂ x y+h^4*c₄ x y+h^6*c₆ x y

/-- The full residual polynomial, separated at order eight. The last
six arguments are local remainders at the two endpoint areas. -/
def tail (x y h i j k l q' r : ℝ) :=
  i+j+k*y/4+l+q'*x^2/8-5*r*x^3/16-96663*x^6*y^2/524288+
  10269*x^5*y^3/131072-30063*x^4*y^4/524288 +
  h^2*(-i*y^2/8-5*j*y^2/32-21*k*y^3/128-61*q'*x^4/256+
      489*r*x^5/512+9794025*x^6*y^4/33554432-1125*x^4*y^6/131072) +
  h^4*(27*i*y^4/128+507*j*y^4/2048-2*k*r+l*x^4/128+
      19563*q'*x^6/16384+10125*x^6*y^6/524288) +
  h^6*(-1125*i*y^6/1024+j*q'-9*l*x^6/512)+h^8*i*l

def high (x y h : ℝ) := tail x y h
   (x^8*((residualJ (h*x)+residualL (h*x))/2))
   (x^8*((residualJ (h*x)-residualL (h*x))/2))
   (x^7*residualK (h*x)) (y^8*residualI (h*y))
   (y^6*residualQ (h*y)) (y^5*residualR (h*y))

def center (x y h : ℝ) :=
   (J₀ (h*x)+L₀ (h*x))/2 * I₀ (h*y) +
   (J₀ (h*x)-L₀ (h*x))/2 * Q₀ (h*y) - 2*K₀ (h*x)*R₀ (h*y)

theorem sixth (x y h : ℝ) :
    center x y h = main x y h + h^8*high x y h := by
  unfold center
  rw [seriesJ,seriesL,seriesI,seriesQ,seriesK,seriesR]
  unfold main c₂ c₄ c₆ high tail
  ring

end ModularTime.Gowdy

