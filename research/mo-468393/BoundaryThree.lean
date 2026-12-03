import Mathlib

namespace PrefixBoundaryThree

-- The symmetric matrix in the basis of primitive lifts T, A, C.
-- The rational parameters b and d stand for B_(n+1) and B_(n+3).
def gramTT (n b d : ℚ) := 4*n*(n+1)*(2*n+1)*(2*n+3)/9 *
    ((2*n+1)*(2*n+3)*b+(n+2)*(2*n+5)*d)
def gramTA (n b d : ℚ) := 4*n*(n+1)*(2*n+1)*(2*n+3) *
    ((2*n+1)*b+(n+2)*d)
def gramTC (n b d : ℚ) := 8*n*(n+1)*(2*n+1)*(2*n+3)/3*(2*b+d)
def gramAA (n b d : ℚ) := 12*n*(n+1)*(2*n+1)*((6*n+3)*b+(3*n+2)*d)
def gramAC (n b d : ℚ) := 24*n*(2*n+1)*((2*n+2)*b+(n-1)*d)
def gramCC (n b d : ℚ) := 8*n*((8*n+7)*b+(4*n-19)*d)

def determinant (n b d : ℚ) :=
  let a := gramTT n b d
  let e := gramTA n b d
  let c := gramTC n b d
  let f := gramAA n b d
  let g := gramAC n b d
  let h := gramCC n b d
  a*(f*h-g*g)-e*(e*h-c*g)+c*(e*g-c*f)

theorem factorization (n b d : ℚ) :
    determinant n b d = 256/3*d*n^3*(n+1)*(2*n+1)^2*(2*n+3) *
      (n*b+(n+4)*d)*((2*n+1)*(n+1)*b+(n+4)*(n+5)*d) := by
  unfold determinant gramTT gramTA gramTC gramAA gramAC gramCC
  ring

-- Euler's formula gives b=-z*d and z<1/2 for odd n>=7.
theorem nonzero_of_ratio (n d z : ℚ) (hn : 0 < n) (hd : d ≠ 0)
    (hz : z ≤ 1/2) : determinant n (-z*d) d ≠ 0 := by
  have h₁ : 0 < n+4-n*z := by nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hz)]
  have h₂ : 0 < (n+4)*(n+5)-(2*n+1)*(n+1)*z := by
    nlinarith [mul_nonneg (show 0 ≤ (2*n+1)*(n+1) by positivity) (sub_nonneg.mpr hz)]
  have e₁ : n*(-z*d)+(n+4)*d = (n+4-n*z)*d := by ring
  have e₂ : (2*n+1)*(n+1)*(-z*d)+(n+4)*(n+5)*d =
      ((n+4)*(n+5)-(2*n+1)*(n+1)*z)*d := by ring
  rw [factorization, e₁, e₂]
  have hpos : 0 < (256/3 : ℚ)*n^3*(n+1)*(2*n+1)^2*(2*n+3)*
      (n+4-n*z)*((n+4)*(n+5)-(2*n+1)*(n+1)*z) := by positivity
  convert mul_ne_zero (ne_of_gt hpos) (pow_ne_zero 3 hd) using 1
  ring

theorem small_dimensions :
    determinant 3 (-1/30) (1/42) ≠ 0 ∧ determinant 5 (1/42) (-1/30) ≠ 0 := by
  norm_num [factorization]

end PrefixBoundaryThree
