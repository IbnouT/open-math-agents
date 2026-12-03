import Mathlib

namespace FaroRigidity

abbrev Stream (α : Type*) := ℕ → ℕ → α

def Period {α : Type*} (q : ℕ → α) (m : ℕ) : Prop := ∀ j, q (j + m) = q j

def Matches {α : Type*} (s : Stream α) (q : ℕ → α) (f w : ℕ) : Prop :=
  ∀ j < f*w, s w j = q j

private theorem step_multiple {α : Type*} {q : ℕ → α} {p : ℕ}
    (h : Period q p) (j k : ℕ) : q (j + p*k) = q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

/-- Properties of the two slot enumerations of a repeated merge row. -/
structure Slots (a b : ℕ) where
  l : ℕ → ℕ
  r : ℕ → ℕ
  lstep : ∀ i, l (i+a) = l i + (a+b)
  rstep : ∀ i, r (i+b) = r i + (a+b)
  lbound : ∀ i w, l i < (a+b)*w ↔ i < a*w
  rbound : ∀ i w, r i < (a+b)*w ↔ i < b*w
  cover : ∀ j, (∃ i, l i = j) ∨ (∃ i, r i = j)

/-- A width-indexed colored word built from monochrome leaves, concatenation
and repeated merge rows. Values off the end of the finite word are arbitrary. -/
inductive Recipe {α : Type*} : ℕ → Stream α → Prop
  | leaf (s : Stream α) (c : α) (h : ∀ w j, j < w → s w j = c) : Recipe 1 s
  | concat {a b : ℕ} {x y z : Stream α} (ha : 0<a) (hb : 0<b)
      (left : Recipe a x) (right : Recipe b y)
      (hl : ∀ w j, j<a*w → z w j=x w j)
      (hr : ∀ w j, j<b*w → z w (j+a*w)=y w j) : Recipe (a+b) z
  | merge {a b : ℕ} {x y z : Stream α} (ha : 0<a) (hb : 0<b)
      (left : Recipe a x) (right : Recipe b y) (p : Slots a b)
      (hl : ∀ w j, j<a*w → z w (p.l j)=x w j)
      (hr : ∀ w j, j<b*w → z w (p.r j)=y w j) : Recipe (a+b) z

private theorem slot_period {α : Type*} {q : ℕ → α} {m a n : ℕ} {u : ℕ → ℕ}
    (h : Period q m) (hs : ∀ j, u (j+a)=u j+n) :
    Period (fun j => q (u j)) (a*m) := by
  have shift (j k : ℕ) : u (j+a*k)=u j+n*k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hs, ih, Nat.mul_succ, Nat.add_assoc]
  intro j
  change q (u (j+a*m))=q (u j)
  rw [shift, Nat.mul_comm n m]
  exact step_multiple h _ _

/-- The colored periodicity and all-width agreement clauses of the mask lemma. -/
theorem color_rigidity {α : Type*} {f : ℕ} {s : Stream α} (tree : Recipe f s) :
    ∀ (q : ℕ → α) (m w : ℕ), (0 < m) → Period q m → m*(f-1).factorial ≤ w →
      Matches s q f w → Period q f ∧ ∀ v, Matches s q f v := by
  induction tree with
  | leaf s c hc =>
    intro q m w hm hq hw matchw
    have hm' : m ≤ w := by simpa using hw
    have allq (j : ℕ) : q j = c := by
      have hj : j%m < m := Nat.mod_lt _ hm
      have H := matchw (j%m) (by simp; omega)
      rw [hc _ _ (by omega)] at H
      have E := step_multiple hq (j%m) (j/m)
      rw [Nat.mod_add_div] at E
      exact E.trans H.symm
    constructor
    · intro j; rw [allq (j+1),allq j]
    · intro v j hj; rw [allq, hc _ _ (by simpa using hj)]
  | @concat a b x y z ha hb _ _ hl hr ihl ihr =>
    intro q m w hm hq hw matchw
    have A : m*(a-1).factorial ≤ w :=
      le_trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))) hw
    have B : m*(b-1).factorial ≤ w :=
      le_trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))) hw
    obtain ⟨pa,xa⟩ := ihl q m w hm hq A (by
      intro j hj
      rw [← hl w j hj]
      exact matchw _ (by rw [Nat.add_mul]; omega))
    obtain ⟨pb,yb⟩ := ihr q m w hm hq B (by
      intro j hj
      rw [← hr w j hj, ← step_multiple pa j w]
      exact matchw _ (by rw [Nat.add_mul]; omega))
    constructor
    · intro j; rw [← Nat.add_assoc, pb, pa]
    · intro v j hj
      by_cases h : j<a*v
      · exact (hl _ _ h).trans (xa _ _ h)
      · rw [Nat.add_mul] at hj
        have k : j-a*v < b*v := by omega
        have E := (hr _ _ k).trans (yb _ _ k)
        rw [← step_multiple pa (j-a*v) v, Nat.sub_add_cancel (by omega : a*v≤j)] at E
        exact E
  | @merge a b x y z ha hb _ _ p hl hr ihl ihr =>
    intro q m w hm hq hw matchw
    have bound (d : ℕ) (hd : 0<d) (hdn : d≤a+b-1) : d*m*(d-1).factorial ≤ w := by
      have hfac : d*(d-1).factorial = d.factorial := by
        cases d with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      calc
        d*m*(d-1).factorial = m*(d*(d-1).factorial) := by ring
        _ = m*d.factorial := by rw [hfac]
        _ ≤ m*(a+b-1).factorial := Nat.mul_le_mul_left _ (Nat.factorial_le hdn)
        _ ≤ w := hw
    obtain ⟨pa,xa⟩ := ihl (fun j => q (p.l j)) (a*m) w (Nat.mul_pos ha hm)
      (slot_period hq p.lstep) (bound a ha (by omega)) (by
        intro j hj
        exact (hl w j hj).symm.trans (matchw _ ((p.lbound j w).mpr hj)))
    obtain ⟨pb,yb⟩ := ihr (fun j => q (p.r j)) (b*m) w (Nat.mul_pos hb hm)
      (slot_period hq p.rstep) (bound b hb (by omega)) (by
        intro j hj
        exact (hr w j hj).symm.trans (matchw _ ((p.rbound j w).mpr hj)))
    constructor
    · intro j
      rcases p.cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [← p.lstep]; exact pa i
      · rw [← p.rstep]; exact pb i
    · intro v j hj
      rcases p.cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · have H := (p.lbound i v).mp hj; exact (hl v i H).trans (xa v i H)
      · have H := (p.rbound i v).mp hj; exact (hr v i H).trans (yb v i H)

end FaroRigidity
