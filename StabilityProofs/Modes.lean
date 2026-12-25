import StabilityProofs.Model

namespace Multi
def den (P : Plant) (q : ℝ) := P.a + P.b*q + P.c*q^2 + P.d*q^3 + P.e*q^4
def num (P : Plant) (q : ℝ) := P.f*q + P.g*q^2 + P.h*q^3
def mode (c b q : ℝ) := 1-c*q+b*q^2

theorem M5_modes (q : ℝ) :
    den P5 q = 100*mode (4/5) (4/5) q * mode (-11/10) (4/5) q ∧
    num P5 q = 100*q*(mode (-11/10) (4/5) q + mode (4/5) (4/5) q) := by
  constructor <;> norm_num [den,num,P5,mode] <;> ring

theorem M10_modes (q : ℝ) :
    den P10 q = 10000*mode (43/25) (4/5) q * mode (-13/25) (49/50) q ∧
    num P10 q = 10000*q*(mode (-13/25) (49/50) q + 13/50 * mode (43/25) (4/5) q) := by
  constructor <;> norm_num [den,num,P10,mode] <;> ring

theorem endpoint : den P5 (-1) + (91/165)*num P5 (-1) = 0 := by
  norm_num [den,num,P5]

theorem improvement {r t : ℝ} (h : 91/165 ≤ r) (l : 7642728/10000000 ≤ t) :
    k5 < (1-165/1000)*r ∧ k10 < (1-416/1000)*t := by
  unfold k5 k10
  constructor <;> linarith
end Multi
