import Mathlib

/- The two-variable part of MathOverflow 468393, stated on functions.
   Symmetric functions invariant under simultaneous negation include all
   symmetric homogeneous polynomials of even degree. -/
namespace PrefixSumsTwo

abbrev F := ℚ → ℚ → ℚ

def SymEven (f : F) : Prop :=
  (∀ x y, f x y = f y x) ∧ (∀ x y, f (-x) (-y) = f x y)

def psi (f : F) (x y : ℚ) := f x (x+y) + f y (x+y)
def twist (f : F) (x y : ℚ) := f x (-y)
def rotSum (f : F) (x y : ℚ) := f (x-y) x + f y (y-x)

private theorem twist_closed {f : F} (h : SymEven f) : SymEven (twist f) := by
  constructor
  · intro x y
    calc
      f x (-y) = f (-y) x := h.1 _ _
      _ = f y (-x) := by simpa using (h.2 y (-x))
  · intro x y
    simpa [twist] using h.2 x (-y)

private theorem psi_closed {f : F} (h : SymEven f) : SymEven (psi f) := by
  constructor
  · intro x y
    simp only [psi, add_comm y x]
    exact add_comm _ _
  · intro x y
    simp only [psi, ← neg_add, h.2]

private theorem twist_psi {f : F} (h : SymEven f) : twist (psi f) = rotSum f := by
  funext x y
  simp only [twist, psi, rotSum, ← sub_eq_add_neg]
  rw [h.1 x (x-y)]
  have e : f (-y) (x-y) = f y (y-x) := by
    simpa only [neg_sub] using h.2 y (y-x)
  rw [e]

private theorem square {f : F} (h : SymEven f) (x y : ℚ) :
    rotSum (rotSum f) x y = rotSum f x y + 2 * f x y := by
  unfold rotSum
  have a : x-y-x = -y := by ring
  have b : x-(x-y) = y := by ring
  have c : y-(y-x) = x := by ring
  have d : y-x-y = -x := by ring
  rw [a,b,c,d]
  have e : f (-y) (x-y) = f y (y-x) := by
    simpa only [neg_sub] using h.2 y (y-x)
  have g : f (y-x) (-x) = f (x-y) x := by
    simpa only [neg_sub] using h.2 (x-y) x
  rw [e, g]
  ring

theorem psi_injective_on : Set.InjOn psi {f | SymEven f} := by
  intro f hf g hg eq
  have h : rotSum f = rotSum g := (twist_psi hf).symm.trans ((congrArg twist eq).trans (twist_psi hg))
  funext x y
  have a := square hf x y
  have b := square hg x y
  rw [h] at a
  linarith

def inv (g : F) (x y : ℚ) := (rotSum (twist g) x y - twist g x y)/2

theorem psi_inverse {g : F} (hg : SymEven g) : SymEven (inv g) ∧ psi (inv g) = g := by
  let h := twist g
  have hh : SymEven h := twist_closed hg
  have ha : SymEven (rotSum h) := by
    rw [← twist_psi hh]
    exact twist_closed (psi_closed hh)
  have hi : SymEven (inv g) := by
    constructor
    · intro x y
      change (rotSum h x y - h x y)/2 = (rotSum h y x - h y x)/2
      rw [ha.1 x y, hh.1 x y]
    · intro x y
      change (rotSum h (-x) (-y) - h (-x) (-y))/2 = (rotSum h x y - h x y)/2
      rw [ha.2, hh.2]
  refine ⟨hi, ?_⟩
  funext x y
  have e := congrFun (congrFun (twist_psi hi) x) (-y)
  simp only [twist, neg_neg] at e
  rw [e]
  have b := square hh x (-y)
  change (rotSum h (x- -y) x - h (x- -y) x)/2 +
      (rotSum h (-y) (-y-x) - h (-y) (-y-x))/2 = g x y
  change rotSum h (x- -y) x + rotSum h (-y) (-y-x) =
      (h (x- -y) x + h (-y) (-y-x)) + 2 * h x (-y) at b
  have hxy : h x (-y) = g x y := by simp [h, twist]
  rw [hxy] at b
  linarith

end PrefixSumsTwo
