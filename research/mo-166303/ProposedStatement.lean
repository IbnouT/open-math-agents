import Mathlib

/-!
# Covariance matrix for number of powers in a word

Source: https://mathoverflow.net/questions/166303
Credit: @zarnab222-dev

The source lets O_k(w) be the number of occurrences of k-th powers u^k (u nonempty) as factors
of a binary word w of length n, takes w uniformly at random, and reports the covariance matrices
Sigma_2 = (1/4)(1), Sigma_3 = (1/16)(8 4; 4 3), Sigma_4 = (1/64)(60 40 18; 40 32 12; 18 12 7).
This formulation asks how covariances compare with the means for fixed exponents as word length grows, and includes the relative variance estimate that yields concentration. General statement: @IbnouT with OpenAI Codex. A word of length n is a function
Fin n -> Bool; an occurrence of a k-th power is a pair (start position i, period L >= 1) with
i + k L <= n and w (i + j) = w (i + j mod L) for all j < k L. The covariance is
E[O_a O_b] - E[O_a] E[O_b] under the uniform distribution on the 2^n words.
-/

namespace OMA.S_mo_166303

/-- Letter at position `m` of a word of length `n` (false outside the word). -/
def letter {n : ℕ} (w : Fin n → Bool) (m : ℕ) : Bool :=
  if h : m < n then w ⟨m, h⟩ else false

/-- Number of occurrences of `k`-th powers in `w`: pairs (start `i`, period `L ≥ 1`). -/
def occ (k : ℕ) {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.range n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ =>
    p.1 + k * p.2 ≤ n ∧ ∀ j < k * p.2, letter w (p.1 + j) = letter w (p.1 + j % p.2))).card

/-- Covariance of `O_a` and `O_b` for a uniformly random binary word of length `n`. -/
def cov (n a b : ℕ) : ℚ :=
  (∑ w : Fin n → Bool, (occ a w * occ b w : ℚ)) / 2 ^ n -
    ((∑ w : Fin n → Bool, (occ a w : ℚ)) / 2 ^ n) * ((∑ w : Fin n → Bool, (occ b w : ℚ)) / 2 ^ n)

/-- Expected number of k-th powers in a uniformly random n-letter binary word. -/
def meanCount (n k : ℕ) : ℚ := (∑ w : Fin n → Bool, (occ k w : ℚ)) / 2^n

/-- Fixed-exponent covariance has the same order as the mean. The relative variance tends
to zero with a quantitative bound, as suggested by the source's question about Chebyshev. -/
theorem main :
    (∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∃ c C : ℚ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 * max k l ≤ n → c * meanCount n k ≤ cov n k l ∧ cov n k l ≤ C * meanCount n k) ∧
    (∀ k n : ℕ, 2 ≤ k → 2*k ≤ n →
      cov n k k / (meanCount n k)^2 ≤ (96 * (k:ℚ) * ((2:ℚ)^(k-1))^2) / n) := by
  sorry

end OMA.S_mo_166303
