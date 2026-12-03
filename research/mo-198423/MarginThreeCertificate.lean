import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Integer coefficient certificates for the three-by-three case of MO 198423.
The sampling and interpolation arguments connecting these checks to the
inequality are in the accompanying proof. -/
namespace KashyapFinite
def members (mask : ℕ) : List ℕ :=
  (List.range 6).filter fun j => mask.testBit j
def terms (i : ℕ) : List (ℕ × ℤ) :=
  [(0,3), (63,1), (2^i,1)] ++
  (List.range 3).flatMap (fun a => (List.range 3).flatMap fun b =>
    let p := 2^a + 2^(b+3)
    [(63-p,1),(p,-1)]) ++
  ((List.range 6).filter (· != i)).map (fun j => (63-2^j,-1))
def extraMasks : List ℕ :=
  (List.range 64).filter fun j => (j &&& 54) == j
def largeTerms (d e : ℕ) : List (ℕ × ℕ × ℕ × ℤ) :=
  (terms 0).map fun (mask,v) =>
    let n := (members mask).length
    (mask, 2*n, (2+d)*n + e*((members mask).filter (3 ≤ ·)).length, v)
def choose' (n k : ℕ) : ℕ := Nat.fast_choose n k
theorem choose'_spec (n k : ℕ) : choose' n k = n.choose k :=
  congrFun (congrFun Nat.choose_eq_fast_choose.symm n) k
def largeRow (d e mask h : ℕ) : Bool :=
  let xs := ((largeTerms d e).filter (fun t => (mask &&& t.1) == mask && h ≤ t.2.1)).map
    (fun t => (t.2.2.1-h, t.2.2.2 * (choose' t.2.1 h : ℤ)))
  (List.range (6*(2+d)+3*e+1)).all fun k =>
    decide (0 ≤ (xs.map (fun (n,v) => v*(choose' n k : ℤ))).sum)
def large (d e : ℕ) : Bool :=
  extraMasks.all fun mask => (List.range 13).all fun h => largeRow d e mask h
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem large00 : large 0 0 = true := by decide +kernel
theorem large01 : large 0 1 = true := by decide +kernel
theorem large10 : large 1 0 = true := by decide +kernel
theorem large11 : large 1 1 = true := by decide +kernel

-- The bits of the mask flag a positive excess beyond the common minimum.
def smallSizes (s flag h : ℕ) : List ℕ :=
  (List.range 6).map fun j => (if j < 3 then h else s-h) + (flag.testBit j).toNat

def small (s flag h i : ℕ) : Bool :=
  let sizes := smallSizes s flag h
  let ts := (terms i).map fun (mask,v) =>
    (mask, ((members mask).map (fun j => sizes[j]!)).sum, v)
  (extraMasks.filter (fun m => (m &&& flag) == m)).all fun m =>
    let xs := ts.filter fun t => (m &&& t.1) == m
    (List.range (sizes.sum+1)).all fun k =>
      decide (0 ≤ (xs.map fun t => t.2.2*(choose' t.2.1 k : ℤ)).sum)

-- Masks of two sorted pairs, with a positive excess in at least one group.
def flags : List ℕ := [32,48,4,36,52,6,38,54]
def smallFamily (s : ℕ) : Bool :=
  flags.all fun m => (List.range (s+1)).any fun h => (List.range 6).any fun i => small s m h i

theorem small0 : smallFamily 0 = true := by decide +kernel
theorem small1 : smallFamily 1 = true := by decide +kernel
theorem small2 : smallFamily 2 = true := by decide +kernel
theorem small3 : smallFamily 3 = true := by decide +kernel

def expEntropy (n m b : ℕ) : ℕ :=
  ((List.range (min m b + 1)).filter (fun x => m-x ≤ n-b)).foldl
    (fun p x => p * (choose' b x)^((choose' b x)*(choose' (n-b) (m-x)))) 1

def uniform (b m : ℕ) : Bool :=
  let n := 3*b
  let c := choose' n m
  let g := fun s => expEntropy n m s
  (List.range (b+1)).any fun h => (List.range 6).any fun i =>
    let sizes := smallSizes b 0 h
    let omittedSize := sizes[i]!
    let others := ((List.range 6).filter (fun j => j != i)).map fun j => g (sizes[j]!)
    decide (g (n-b)^9 * others.prod < c^(3*c) * g b^9 * g (n-omittedSize))

def exceptions : Bool :=
  [1,2,3].all fun b => (List.range (3*b/2)).all fun m => uniform b (m+1)

theorem uniformCases : exceptions = true := by decide +kernel
end KashyapFinite
