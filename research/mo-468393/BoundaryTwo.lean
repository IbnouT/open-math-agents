import Mathlib

/- Algebraic step in the two-dimensional kernel calculation for MO 468393.
   b denotes B_(n+2)/(n+2); the other three parameters are the
   unevaluated logarithmic coefficients in the coefficient formulas. -/
namespace PrefixBoundaryTwo

private def j₀ (n b u v : ℚ) : ℚ :=
  b*n*(n-1)/2 - n*(n+1)*u/2 - (n-1)*v
private def j₁ (n b u v : ℚ) : ℚ :=
  -b*n - n*(n+1)*u/2 - n*v
private def j₂ (n b u v : ℚ) : ℚ :=
  b - n*(n+1)*u/2 - (n+1)*v
private def k₀ (n b w : ℚ) : ℚ := -b*n*(n+1)/2 - w
private def k₁ (n b w : ℚ) : ℚ := b*(n+1) - w
private def k₂ (b w : ℚ) : ℚ := -b - w

def uniformT (n b u v : ℚ) : ℚ :=
  n*(2*n+1)*(2*n+2)*(j₀ n b u v - 2*j₁ n b u v + j₂ n b u v)
def deletionT (n b w : ℚ) : ℚ :=
  n*(2*n+1)*(2*n+2)*(-(2*n+1)*k₀ n b w + (4*n+4)*k₁ n b w - (2*n+3)*k₂ b w)
def uniformA (n b u v : ℚ) : ℚ :=
  2*n*((3*n+2)*j₀ n b u v - (5*n+3)*j₁ n b u v +
      (2*n+2)*j₂ n b u v + n*(n+1)*u/2)
def deletionA (n b w : ℚ) : ℚ :=
  -2*n*(2*n+1)*((3*n+2)*k₀ n b w - (5*n+5)*k₁ n b w + (2*n+3)*k₂ b w)

theorem entries (n b u v w : ℚ) :
    uniformT n b u v = b*(n+2)*n*(n+1)^2*(2*n+1) ∧
    deletionT n b w - uniformT n b u v = n*(b*(n+2)*2*(n+1)*(2*n+1)*(n^2+3*n+3)) ∧
    uniformA n b u v = b*(n+2)*n*(3*n^2+3*n+2) ∧
    deletionA n b w - uniformA n b u v = n*(b*(n+2)*2*(3*n^3+9*n^2+11*n+3)) := by
  dsimp [uniformT, deletionT, uniformA, deletionA, j₀, j₁, j₂, k₀, k₁, k₂]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem determinant (n b u v w : ℚ) :
    uniformT n b u v * (deletionA n b w - uniformA n b u v) -
      uniformA n b u v * (deletionT n b w - uniformT n b u v) =
        n * (-2*n*(n+1)*(n+3)*(2*n+1)*(b*(n+2))^2) := by
  obtain ⟨ut, dt, ua, da⟩ := entries n b u v w
  rw [da, dt, ut, ua]
  ring

end PrefixBoundaryTwo
