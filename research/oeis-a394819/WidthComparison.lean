import Mathlib

namespace FaroWidth

def SameAt (f g : ℕ → ℕ → ℤ) (w : ℕ) : Prop := ∀ j < w, f w j = g w j

private theorem iterate_shift (h : ℕ → ℤ) (p : ℕ) (a : ℤ)
    (step : ∀ i, h (i+p) = h i + a) (r k : ℕ) :
    h (r+k*p) = h r + (k:ℤ)*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]
    push_cast
    ring

-- Each card position has an integer translation on either axis by a common
-- positive period. Along one residue of the width this is an exact cutoff.
theorem comparison_iff (f g : ℕ → ℕ → ℤ) (p r k : ℕ) (hp : 0 < p)
    (a b c d : ℤ)
    (fw : ∀ w j, f (w+p) j = f w j + a) (fj : ∀ w j, f w (j+p) = f w j + b)
    (gw : ∀ w j, g (w+p) j = g w j + c) (gj : ∀ w j, g w (j+p) = g w j + d)
    (hwidth : p < r+k*p) (hk : (f r 0 - g r 0).natAbs < k) :
    SameAt f g (r+k*p) ↔ a=c ∧ b=d ∧ ∀ j < p, f r j = g r j := by
  have F (j : ℕ) := iterate_shift (fun w => f w j) p a (fun w => fw w j) r k
  have G (j : ℕ) := iterate_shift (fun w => g w j) p c (fun w => gw w j) r k
  constructor
  · intro h
    have h0 := h 0 (by omega)
    have hp' := h p hwidth
    have hbd : b = d := by
      have hfj : f (r+k*p) p = f (r+k*p) 0 + b := by simpa using fj (r+k*p) 0
      have hgj : g (r+k*p) p = g (r+k*p) 0 + d := by simpa using gj (r+k*p) 0
      rw [hfj,hgj,h0] at hp'
      omega
    have hk' : |f r 0 - g r 0| < (k:ℤ) := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_lt.mpr hk)
    rw [F, G] at h0
    have hac : a = c := by
      rw [abs_lt] at hk'
      rcases lt_trichotomy a c with H|H|H
      · have H' : 1 ≤ c-a := by omega
        nlinarith [mul_nonneg (show (0:ℤ) ≤ k by positivity) (show 0 ≤ c-a-1 by omega)]
      · exact H
      · have H' : 1 ≤ a-c := by omega
        nlinarith [mul_nonneg (show (0:ℤ) ≤ k by positivity) (show 0 ≤ a-c-1 by omega)]
    refine ⟨hac,hbd,?_⟩
    intro j hj
    have h' := h j (by omega)
    rw [F,G,hac] at h'
    omega
  · rintro ⟨rfl,rfl,base⟩ j _
    have H : ∀ s, f r s = g r s := by
      intro s
      induction s using Nat.strong_induction_on with
      | h s ih =>
        by_cases hsmall : s < p
        · exact base s hsmall
        · have eq : s = (s-p)+p := by omega
          conv_lhs => rw [eq, fj]
          conv_rhs => rw [eq, gj]
          rw [ih (s-p) (by omega)]
    rw [F,G,H]

inductive Position where
  | card
  | shift (l : ℕ) (child : Position)
  | multiply (k h : ℕ) (child : Position)
  | longSide (k h : ℕ) (hk : 0 < k) (child : Position)

def Position.eval : Position → ℕ → ℕ → ℤ
  | .card, _, j => j
  | .shift l t, w, j => t.eval w j + (l:ℤ)*w
  | .multiply k h t, w, j => (k+1:ℤ)*t.eval w j+h
  | .longSide k h _ t, w, j => t.eval w j + t.eval w j / k + h

theorem Position.periods (t : Position) :
    ∃ p : ℕ, 0 < p ∧ ∃ a b : ℤ,
      (∀ w j, t.eval (w+p) j = t.eval w j + a) ∧
      (∀ w j, t.eval w (j+p) = t.eval w j + b) := by
  induction t with
  | card => exact ⟨1,by decide,0,1,by simp [eval],by simp [eval]⟩
  | shift l t ih =>
    obtain ⟨p,hp,a,b,W,J⟩ := ih
    refine ⟨p,hp,a+l*p,b,?_,?_⟩
    · intro w j
      simp only [eval,W,Nat.cast_add]
      ring
    · intro w j
      simp only [eval,J]
      ring
  | multiply k h t ih =>
    obtain ⟨p,hp,a,b,W,J⟩ := ih
    refine ⟨p,hp,(k+1)*a,(k+1)*b,?_,?_⟩
    · intro w j
      simp only [eval,W]
      ring
    · intro w j
      simp only [eval,J]
      ring
  | longSide k h hk t ih =>
    obtain ⟨p,hp,a,b,W,J⟩ := ih
    have nk : (k:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
    refine ⟨k*p,Nat.mul_pos hk hp,((k:ℤ)+1)*a,((k:ℤ)+1)*b,?_,?_⟩
    · intro w j
      have H := iterate_shift (fun i => t.eval i j) p a (fun i => W i j) w k
      simp only [eval,H,Int.add_mul_ediv_left _ _ nk]
      ring
    · intro w j
      have H := iterate_shift (fun i => t.eval w i) p b (fun i => J w i) j k
      simp only [eval,H,Int.add_mul_ediv_left _ _ nk]
      ring

end FaroWidth
