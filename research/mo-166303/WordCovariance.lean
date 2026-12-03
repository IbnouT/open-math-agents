import OMAStatements.S_mo_166303

/-! An all-length covariance formula for the statistic in MO 166303. -/
namespace WordCovariance
open Finset OMA.S_mo_166303
open scoped BigOperators
noncomputable section
open Classical

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Edges (n : ℕ) := Fin n → Fin n → Prop

def respects {n : ℕ} (r : Edges n) (w : Word n) : Prop :=
  ∀ x y, r x y → w x = w y

/-- One freely chosen bit for each connected component of the equality graph. -/
def coloringEquiv {n : ℕ} (r : Edges n) :
    {w : Word n // respects r w} ≃ (Quot r → Bool) where
  toFun w := Quot.lift w.val w.property
  invFun v := ⟨fun x => v (Quot.mk r x), fun _ _ h => congrArg v (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv _ :=  funext fun q => Quot.inductionOn q (fun _ => rfl)

def classes {n : ℕ} (r : Edges n) := Nat.card (Quot r)

lemma coloring_sum {n : ℕ} (r : Edges n) :
    (∑ w : Word n, (if respects r w then 1 else 0 : ℚ)) = 2 ^ classes r := by
  classical
  have : Finite (Quot r) := Finite.of_surjective _ Quot.mk_surjective
  have h := Nat.card_congr (coloringEquiv r)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [sum_boole]
  exact_mod_cast h

def windows (n k : ℕ) := ((range n) ×ˢ Icc 1 n).filter (fun p => p.1 + k*p.2 ≤ n)

def edges (n k : ℕ) (p : ℕ × ℕ) : Edges n := fun x y =>
  ∃ j < k*p.2, p.1+j = x.val ∧ p.1+j%p.2 = y.val

lemma matches_iff_respects {n k : ℕ} (w : Word n) (p : ℕ × ℕ) (h : p.1+k*p.2 ≤ n) :
    (∀ j < k*p.2, letter w (p.1+j) = letter w (p.1+j%p.2)) ↔
      respects (edges n k p) w := by
  constructor
  · intro H x y ⟨j,hj,hx,hy⟩
    simpa [hx,hy,letter] using H j hj
  · intro H j hj
    have h₁ : p.1+j < n := by omega
    have h₂ : p.1+j%p.2 < n := by have := Nat.mod_le j p.2; omega
    simpa [letter,h₁,h₂] using
      H ⟨p.1+j,h₁⟩ ⟨p.1+j%p.2,h₂⟩ ⟨j,hj,rfl,rfl⟩

lemma occ_sum {n k : ℕ} (w : Word n) :
    (occ k w : ℚ) = ∑ p ∈ windows n k, if respects (edges n k p) w then 1 else 0 := by
  classical
  rw [sum_boole]
  congr 1
  unfold occ windows
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp,h,hm⟩
    exact ⟨⟨hp,h⟩,(matches_iff_respects w p h).mp hm⟩
  · rintro ⟨⟨hp,h⟩,hm⟩
    exact ⟨hp,h,(matches_iff_respects w p h).mpr hm⟩

def unionEdges {n : ℕ} (r s : Edges n) : Edges n := fun x y => r x y ∨ s x y

lemma joint_sum {n : ℕ} (r s : Edges n) :
    (∑ w : Word n, (if respects r w then 1 else 0 : ℚ) *
                    (if respects s w then 1 else 0 : ℚ)) = 2 ^ classes (unionEdges r s) := by
  rw [← coloring_sum]
  apply sum_congr rfl
  intro w _
  have h : respects (unionEdges r s) w ↔ respects r w ∧ respects s w := by
    simp only [respects,unionEdges,or_imp,forall_and]
  by_cases hr : respects r w <;> by_cases hs : respects s w <;> simp [h,hr,hs]

lemma first_sum (n k : ℕ) :
    (∑ w : Word n, (occ k w : ℚ)) = ∑ p ∈ windows n k, (2:ℚ) ^ classes (edges n k p) := by
  simp_rw [occ_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => coloring_sum _

lemma second_sum (n k l : ℕ) :
    (∑ w : Word n, (occ k w : ℚ) * (occ l w : ℚ)) =
      ∑ p ∈ windows n k, ∑ q ∈ windows n l,
        (2:ℚ)^classes (unionEdges (edges n k p) (edges n l q)) := by
  simp_rw [occ_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => joint_sum _ _

/-- Exact covariance for all lengths, in terms of the connected components of finite graphs. -/
theorem covariance_graph (n k l : ℕ) :
    cov n k l =
      (∑ p ∈ windows n k, ∑ q ∈ windows n l,
        (2:ℚ)^classes (unionEdges (edges n k p) (edges n l q))) / 2^n -
      ((∑ p ∈ windows n k, (2:ℚ)^classes (edges n k p)) / 2^n) *
      ((∑ q ∈ windows n l, (2:ℚ)^classes (edges n l q)) / 2^n) := by
  unfold cov
  rw [second_sum, first_sum, first_sum]

/-- Scalar labels obeying the same equalities as the binary words. -/
def equalities {n : ℕ} (r : Edges n) : Submodule ℚ (Fin n → ℚ) where
  carrier := {f | ∀ x y, r x y → f x = f y}
  add_mem' := fun hf hg x y h => congrArg₂ (·+·) (hf x y h) (hg x y h)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hf x y h => congrArg (c • ·) (hf x y h)

def equalityEquiv {n : ℕ} (r : Edges n) : equalities r ≃ₗ[ℚ] (Quot r → ℚ) where
  toFun f := Quot.lift f.val f.property
  invFun g := ⟨fun x => g (Quot.mk r x), fun _ _ h => congrArg g (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quot.inductionOn q (fun _ => rfl)
  map_add' _ _ := funext fun q => Quot.inductionOn q (fun _ => rfl)
  map_smul' _ _ := funext fun q => Quot.inductionOn q (fun _ => rfl)

lemma finrank_eq_classes {n : ℕ} (r : Edges n) :
    Module.finrank ℚ (equalities r) = classes r := by
  have : Finite (Quot r) := Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (Quot r)
  simpa [classes,Nat.card_eq_fintype_card] using (equalityEquiv r).finrank_eq

lemma class_inequality {n : ℕ} (r s : Edges n) :
    classes r + classes s ≤ classes (unionEdges r s) + n := by
  have hinf : equalities (unionEdges r s) = equalities r ⊓ equalities s := by
    ext f
    change (∀ x y, r x y ∨ s x y → f x = f y) ↔
      (∀ x y, r x y → f x = f y) ∧ (∀ x y, s x y → f x = f y)
    simp only [or_imp, forall_and]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (equalities r) (equalities s)
  have ht := Submodule.finrank_le (equalities r ⊔ equalities s)
  rw [← hinf, finrank_eq_classes,finrank_eq_classes,finrank_eq_classes] at hs
  have hm : Module.finrank ℚ (Fin n → ℚ) = n := by simp
  rw [hm] at ht
  omega

def jointExcess {n : ℕ} (r s : Edges n) : ℚ :=
  2 ^ classes (unionEdges r s) / 2^n -
    (2 ^ classes r / 2^n) * (2 ^ classes s / 2^n)

lemma jointExcess_nonneg {n : ℕ} (r s : Edges n) : 0 ≤ jointExcess r s := by
  have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (class_inequality r s)
  simp only [pow_add] at h
  unfold jointExcess
  have hd : (0:ℚ) < 2^n := by positivity
  rw [sub_nonneg, div_mul_div_comm, div_le_div_iff₀ (mul_pos hd hd) hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hd.le]

theorem covariance_decomposition (n k l : ℕ) :
    cov n k l = ∑ p ∈ windows n k, ∑ q ∈ windows n l,
      jointExcess (edges n k p) (edges n l q) := by
  rw [covariance_graph]
  simp only [jointExcess,sum_sub_distrib,← sum_div,← mul_sum,← sum_mul]

/-- All entries of the covariance matrix are nonnegative, at every word length. -/
theorem covariance_nonneg (n k l : ℕ) : 0 ≤ cov n k l := by
  rw [covariance_decomposition]
  exact sum_nonneg fun p _ => sum_nonneg fun q _ => jointExcess_nonneg _ _


/-- Compress a periodic interval to its first period, shifting the suffix left. -/
private def compress (i p a x : ℕ) :=
  if x < i then x else if x < i+a then i+(x-i)%p else x-(a-p)

private def expand (i p a y : ℕ) := if y < i+p then y else y+(a-p)

private lemma compress_lt {n i p a x : ℕ} (hp : 0 < p) (ha : p ≤ a)
    (hi : i+a ≤ n) (hx : x < n) : compress i p a x < n-(a-p) := by
  unfold compress
  split <;> (try split) <;> have := Nat.mod_lt (x-i) hp <;> omega

private lemma expand_lt {n i p a y : ℕ} (ha : p ≤ a)
    (hy : y < n-(a-p)) : expand i p a y < n := by
  unfold expand
  split <;> omega

private lemma compress_expand {i p a : ℕ} (ha : p ≤ a) (y : ℕ) :
    compress i p a (expand i p a y) = y := by
  unfold expand
  split
  · rename_i h
    by_cases hi : y < i
    · simp [compress,hi]
    · have hya : y < i+a := by omega
      have hmod : (y-i)%p=y-i := Nat.mod_eq_of_lt (by omega)
      simp [compress,hi,hya,hmod]; omega
  · rename_i h
    have h1 : ¬ y+(a-p) < i := by omega
    have h2 : ¬ y+(a-p) < i+a := by omega
    simp [compress,h1,h2]

private lemma compress_period {i p a j : ℕ} (hj : j < a) :
    compress i p a (i+j) = compress i p a (i+j%p) := by
  have hja : j%p < a := lt_of_le_of_lt (Nat.mod_le j p) hj
  simp [compress, hj, hja]

private def windowEquiv (n k i p : ℕ) (hp : 0 < p) (ha : p ≤ k*p) (hi : i+k*p ≤ n) :
    Quot (edges n k (i,p)) ≃ Fin (n-(k*p-p)) where
  toFun := Quot.lift (fun x => ⟨compress i p (k*p) x, compress_lt hp ha hi x.isLt⟩)
    (by
      intro x y h
      obtain ⟨j,hj,hx,hy⟩ := h
      apply Fin.ext
      change compress i p (k*p) x.val = compress i p (k*p) y.val
      rw [← hx,← hy]
      exact compress_period hj)
  invFun y := Quot.mk _ (⟨expand i p (k*p) y,expand_lt ha y.isLt⟩ : Fin n)
  right_inv y := Fin.ext (compress_expand ha y)
  left_inv t := Quot.inductionOn t (fun x => by
    let a := k*p
    change Quot.mk (edges n k (i,p)) ⟨expand i p a (compress i p a x),_⟩ = Quot.mk _ x
    by_cases h₁ : x.val < i
    · apply congrArg (Quot.mk _)
      apply Fin.ext
      have h₂ : x.val < i+p := by omega
      simp [compress,expand,h₁,h₂]
    by_cases h₂ : x.val < i+a
    · have hm : (x.val-i)%p < p := Nat.mod_lt _ hp
      have hc : i+(x.val-i)%p < i+p := by omega
      apply Eq.symm
      apply Quot.sound
      refine ⟨x.val-i,by change x.val-i < a; omega,by omega,?_⟩
      simp [compress,expand,h₁,h₂,hc]
    · apply congrArg (Quot.mk _)
      apply Fin.ext
      have haa : p ≤ a := ha
      have hc : ¬ x.val-(a-p) < i+p := by omega
      simp [compress,expand,h₁,h₂,hc]; omega)

lemma classes_window {n k i p : ℕ} (hp : 0 < p) (ha : p ≤ k*p) (hi : i+k*p ≤ n) :
    classes (edges n k (i,p)) = n-(k*p-p) := by
  simpa [classes] using Nat.card_congr (windowEquiv n k i p hp ha hi)


private lemma scaled_power {n a : ℕ} (ha : a ≤ n) :
    (2:ℚ)^(n-a) / 2^n = 1 / 2^a := by
  have e : (2:ℚ)^n = 2^(n-a)*2^a := by rw [← pow_add,Nat.sub_add_cancel ha]
  rw [e]
  field_simp

private lemma aligned {n k l i : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (hi : i+l ≤ n) :
    jointExcess (edges n k (i,1)) (edges n l (i,1)) =
       (1-1/(2:ℚ)^(k-1)) / 2^(l-1) := by
  have hmono : ∀ x y, edges n k (i,1) x y → edges n l (i,1) x y := by
    intro x y ⟨j,hj,h⟩
    exact ⟨j, by simpa using lt_of_lt_of_le (by simpa using hj : j < k) hkl, h⟩
  have he : unionEdges (edges n k (i,1)) (edges n l (i,1)) = edges n l (i,1) := by
    funext x y
    exact propext ⟨fun h => h.elim (hmono x y) id, Or.inr⟩
  have ck := classes_window (n:=n) (k:=k) (i:=i) (p:=1) (by decide) (by simpa) (by simpa using (show i+k ≤ n by omega))
  have cl := classes_window (n:=n) (k:=l) (i:=i) (p:=1) (by decide) (by simpa using (show 1 ≤ l by omega)) (by simpa)
  simp only [mul_one] at ck cl
  rw [jointExcess,he,ck,cl,scaled_power (by omega),scaled_power (by omega)]
  ring

/-- The aligned one-letter blocks alone provide an explicit linear lower bound. -/
theorem covariance_lower (n k l : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) (hn : l ≤ n) :
    ((n-l+1 : ℕ):ℚ) * ((1-1/(2:ℚ)^(k-1)) / 2^(l-1)) ≤ cov n k l := by
  classical
  let starts := range (n-l+1)
  let D := starts.image (fun i => (i,1))
  have hstart {i} (hi : i ∈ starts) : i+l ≤ n := by
    change i ∈ range (n-l+1) at hi
    rw [mem_range] at hi
    omega
  have hwin {i} (h : i+l ≤ n) : (i,1) ∈ windows n k ∧ (i,1) ∈ windows n l := by
    simp [windows]; omega
  have hsub : D ⊆ windows n k := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (hwin (hstart hi)).1
  let v := fun p q => jointExcess (edges n k p) (edges n l q)
  have heach {p} (hp : p ∈ D) :
      v p p ≤ ∑ q ∈ windows n l, v p q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact single_le_sum (fun q _ => jointExcess_nonneg _ _) (hwin (hstart hi)).2
  have hconst : (∑ p ∈ D, v p p) =
      ((n-l+1 : ℕ):ℚ) * ((1-1/(2:ℚ)^(k-1)) / 2^(l-1)) := by
    dsimp only [D]
    rw [sum_image (by intro _ _ _ _ h; exact congrArg Prod.fst h)]
    calc
      _ = ∑ _i ∈ starts, ((1-1/(2:ℚ)^(k-1)) / 2^(l-1)) :=
        sum_congr rfl fun i hi => aligned (by omega) hkl (hstart hi)
      _ = _ := by simp [starts]
  rw [← hconst,covariance_decomposition]
  exact (sum_le_sum fun p hp => heach hp).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sum_nonneg (fun q _ => jointExcess_nonneg _ _)))

private lemma eqs_union {n : ℕ} (r s : Edges n) :
    equalities (unionEdges r s) = equalities r ⊓ equalities s := by
  ext f
  change (∀ x y, r x y ∨ s x y → f x = f y) ↔
    (∀ x y, r x y → f x = f y) ∧ (∀ x y, s x y → f x = f y)
  simp only [or_imp,forall_and]

private lemma comm_excess {n : ℕ} (r s : Edges n) : jointExcess r s = jointExcess s r := by
  have h : unionEdges r s = unionEdges s r := by
    funext x y; exact propext or_comm
  simp only [jointExcess,h,mul_comm]

private lemma before_zero {n k l : ℕ} {p q : ℕ × ℕ} (h : p.1+k*p.2 ≤ q.1) :
    jointExcess (edges n k p) (edges n l q) = 0 := by
  let r := edges n k p
  let s := edges n l q
  have top : equalities r ⊔ equalities s = ⊤ := by
    apply top_unique
    intro f _
    let g := fun x : Fin n => if x.val < q.1 then (0:ℚ) else f x
    have hg : g ∈ equalities r := by
      intro x y ⟨j,hj,hx,hy⟩
      have h₁ : x.val < q.1 := by omega
      have h₂ : y.val < q.1 := by have := Nat.mod_le j p.2; omega
      simp [g,h₁,h₂]
    have hd : f-g ∈ equalities s := by
      intro x y ⟨j,hj,hx,hy⟩
      have h₁ : ¬x.val < q.1 := by omega
      have h₂ : ¬y.val < q.1 := by omega
      simp [g,h₁,h₂]
    exact Submodule.mem_sup.mpr ⟨g,hg,f-g,hd,by abel⟩
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (equalities r) (equalities s)
  rw [top, ← eqs_union, finrank_eq_classes, finrank_eq_classes, finrank_eq_classes] at hf
  have he : n + classes (unionEdges r s) = classes r + classes s := by simpa using hf
  change jointExcess r s = 0
  unfold jointExcess
  rw [sub_eq_zero,div_mul_div_comm]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have powe := congrArg (fun t : ℕ => (2:ℚ)^t) he
  simp only [pow_add] at powe
  linear_combination (2:ℚ)^n * powe

private lemma class_mono {n : ℕ} (r s : Edges n) :
    classes (unionEdges r s) ≤ classes r := by
  rw [← finrank_eq_classes, ← finrank_eq_classes, eqs_union]
  exact Submodule.finrank_mono inf_le_left

private lemma excess_le_left {n k i p : ℕ} (s : Edges n)
    (hp : 0 < p) (hk : 2 ≤ k) (hi : i+k*p ≤ n) :
    jointExcess (edges n k (i,p)) s ≤ 1/(2:ℚ)^p := by
  have ha : p ≤ k*p := by nlinarith
  have hb : p ≤ k*p-p := by have := Nat.mul_le_mul_right p hk; omega
  have hw := classes_window hp ha hi
  have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (class_mono (edges n k (i,p)) s)
  calc
    _ ≤ (2:ℚ)^classes (unionEdges (edges n k (i,p)) s) / 2^n := by
      unfold jointExcess; exact sub_le_self _ (by positivity)
    _ ≤ (2:ℚ)^classes (edges n k (i,p)) / 2^n := div_le_div_of_nonneg_right h (by positivity)
    _ = 1/(2:ℚ)^(k*p-p) := by rw [hw,scaled_power (by omega)]
    _ ≤ 1/(2:ℚ)^p := by
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)


private def contribution (n k l i p j q : ℕ) : ℚ :=
  if i+k*p ≤ n ∧ j+l*q ≤ n then jointExcess (edges n k (i,p)) (edges n l (j,q)) else 0

private lemma sum_contributions (n k l : ℕ) :
    cov n k l = ∑ i ∈ range n, ∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 n, ∑ j ∈ range n,
      contribution n k l i p j q := by
  rw [covariance_decomposition]
  simp only [windows,sum_filter,sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun p hp => ?_
  rw [sum_comm (s:=Icc 1 n) (t:=range n)]
  by_cases h : i+k*p ≤ n
  · simp [h,contribution]
  · simp [h,contribution]

private lemma start_sum_le {n k l i p q : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hp : 0 < p) (hq : 0 < q) :
    (∑ j ∈ range n, contribution n k l i p j q) ≤ ((k*p+l*q : ℕ):ℚ) / 2^(max p q) := by
  let w : ℚ := 1/2^(max p q)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let J := Ico (i+1-l*q) (i+k*p)
  have bound (j : ℕ) : contribution n k l i p j q ≤ if j ∈ J then w else 0 := by
    unfold contribution
    split
    · rename_i h
      by_cases hj : j ∈ J
      · rw [if_pos hj]
        rcases le_total p q with he|he
        · rw [comm_excess]
          simpa [w,max_eq_right he] using excess_le_left (edges n k (i,p)) hq hl h.2
        · simpa [w,max_eq_left he] using excess_le_left (edges n l (j,q)) hp hk h.1
      · rw [if_neg hj]
        change j ∉ Ico (i+1-l*q) (i+k*p) at hj
        simp only [mem_Ico,not_and] at hj
        by_cases he : i+k*p ≤ j
        · rw [before_zero (p:=(i,p)) (q:=(j,q)) he]
        · have hf : j+l*q ≤ i := by by_contra! hn; have := hj (by omega); omega
          rw [comm_excess,before_zero (p:=(j,q)) (q:=(i,p)) hf]
    · split <;> first | exact hw | exact le_rfl
  have hs : (∑ j ∈ range n, if j ∈ J then w else 0) ≤ J.card*w := by
    rw [← sum_filter]
    calc
      _ = (((range n).filter (· ∈ J)).card : ℚ)*w := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast card_le_card (show (range n).filter (· ∈ J) ⊆ J from fun j h => (mem_filter.mp h).2)
  have hj : J.card ≤ k*p+l*q := by dsimp [J]; rw [Nat.card_Ico]; omega
  calc
    _ ≤ _ := sum_le_sum fun j _ => bound j
    _ ≤ _ := hs
    _ ≤ ((k*p+l*q : ℕ):ℚ)*w := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hw
    _ = _ := by simp [w,div_eq_mul_inv]

private lemma geometric_moments (n : ℕ) :
    (∑ p ∈ Icc 1 n, (p:ℚ)^2 / 2^p) ≤ 6 := by
  have h (m : ℕ) : (∑ p ∈ Icc 1 m, (p:ℚ)^2 / 2^p) +
      ((m:ℚ)^2 + 4*m + 6)/2^m = 6 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      apply Eq.trans _ ih
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1)]
      push_cast
      rw [pow_succ]
      field_simp
      ring
  have := h n
  have hpos : 0 ≤ ((n:ℚ)^2+4*n+6)/2^n := by positivity
  linarith

private def triangleWeight (p q : ℕ) : ℚ := if q ≤ p then (p:ℚ)/2^p else 0

private lemma triangle_sum (n : ℕ) :
    (∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 n, triangleWeight p q) ≤ 6 := by
  calc
    _ = ∑ p ∈ Icc 1 n, (p:ℚ)^2/2^p := by
      apply sum_congr rfl
      intro p hp
      have hpn := (mem_Icc.mp hp).2
      have hh : (Icc 1 n).filter (fun q => q ≤ p) = Icc 1 p := by
        ext q; simp; omega
      simp only [triangleWeight, ← sum_filter,hh,sum_const,Nat.card_Icc,nsmul_eq_mul]
      simp; ring
    _ ≤ 6 := geometric_moments n

/-- The upper bound is uniform in the length and explicit in both exponents. -/
theorem covariance_upper (n k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    cov n k l ≤ 12*((k:ℚ)+l)*n := by
  classical
  let K : ℚ := k+l
  let S := Icc 1 n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have bound (p q : ℕ) :
      ((k*p+l*q : ℕ):ℚ)/2^(max p q) ≤ K*(triangleWeight p q + triangleWeight q p) := by
    have d : 0 < (2:ℚ)^(max p q) := by positivity
    by_cases h : q ≤ p
    · rw [max_eq_left h]
      have g : 0 ≤ triangleWeight q p := by unfold triangleWeight; split <;> positivity
      have hh : (l:ℚ)*q ≤ l*p := by exact_mod_cast Nat.mul_le_mul_left l h
      calc
        _ ≤ K*((p:ℚ)/2^p) := by
          dsimp [K]; push_cast; rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
        _ ≤ _ := by
          rw [show triangleWeight p q = (p:ℚ)/2^p by simp [triangleWeight,h]]
          exact mul_le_mul_of_nonneg_left (by linarith) hK
    · have e : p ≤ q := by omega
      rw [max_eq_right e]
      have hh : (k:ℚ)*p ≤ k*q := by exact_mod_cast Nat.mul_le_mul_left k e
      simp only [triangleWeight,if_neg h,if_pos e,zero_add]
      dsimp [K]; push_cast; rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
  have rev : (∑ p ∈ S, ∑ q ∈ S, triangleWeight q p) ≤ 6 := by
    rw [sum_comm]; exact triangle_sum n
  have full : (∑ p ∈ S, ∑ q ∈ S, K*(triangleWeight p q + triangleWeight q p)) ≤ 12*K := by
    simp only [← mul_sum,sum_add_distrib]
    have := triangle_sum n
    dsimp only [S] at *
    nlinarith [mul_nonneg (show 0 ≤ 12-((∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 n, triangleWeight p q) +
      (∑ p ∈ Icc 1 n, ∑ q ∈ Icc 1 n, triangleWeight q p)) by linarith) hK]
  rw [sum_contributions]
  calc
    _ ≤ ∑ _i ∈ range n, 12*K := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ full
      apply sum_le_sum; intro p hp
      apply sum_le_sum; intro q hq
      exact (start_sum_le hk hl (mem_Icc.mp hp).1 (mem_Icc.mp hq).1).trans (bound p q)
    _ = _ := by simp [K]; ring

lemma covariance_comm (n k l : ℕ) : cov n k l = cov n l k := by
  unfold cov
  simp only [mul_comm]

private lemma ordered_growth (k l : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) :
    ∃ c C : ℚ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2*l ≤ n →
      c*n ≤ cov n k l ∧ cov n k l ≤ C*n := by
  let scale : ℚ := (1-1/(2:ℚ)^(k-1))/2^(l-1)
  have powgt : (1:ℚ) < 2^(k-1) := one_lt_pow₀ (by norm_num) (by omega)
  have hs : 0 < scale := by
    apply div_pos _ (by positivity)
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr powgt)
  refine ⟨scale/2,12*((k:ℚ)+l),by positivity,?_,?_⟩
  · have : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  · intro n hn
    refine ⟨?_,covariance_upper n k l hk (by omega)⟩
    apply le_trans _ (covariance_lower n k l hk hkl (by omega))
    change scale/2*n ≤ ((n-l+1:ℕ):ℚ)*scale
    have count : (n:ℚ) ≤ 2*((n-l+1:ℕ):ℚ) := by exact_mod_cast (show n ≤ 2*(n-l+1) by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr count) hs.le]

/-- Each fixed covariance grows linearly, with strictly positive upper and lower constants. -/
theorem linear_growth (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ c C : ℚ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2*max k l ≤ n →
      c*n ≤ cov n k l ∧ cov n k l ≤ C*n := by
  rcases le_total k l with h|h
  · simpa [max_eq_right h] using ordered_growth k l hk h
  · obtain ⟨c,C,hc,hC,G⟩ := ordered_growth l k hl h
    refine ⟨c,C,hc,hC,fun n hn => ?_⟩
    rw [covariance_comm]; exact G n (by simpa [max_eq_left h] using hn)

def mean (n k : ℕ) : ℚ := (∑ w : Word n, (occ k w : ℚ)) / 2^n

lemma mean_lower (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    ((n-k+1:ℕ):ℚ)/2^(k-1) ≤ mean n k := by
  classical
  let starts := range (n-k+1)
  let D := starts.image (fun i => (i,1))
  have hstart {i} (hi : i ∈ starts) : i+k ≤ n := by
    change i ∈ range (n-k+1) at hi
    rw [mem_range] at hi; omega
  have hsub : D ⊆ windows n k := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := hstart hi
    simp [windows]; omega
  have hsum : (∑ p ∈ D, (2:ℚ)^classes (edges n k p)) / 2^n = ((n-k+1:ℕ):ℚ)/2^(k-1) := by
    dsimp only [D]
    rw [sum_image (by intro _ _ _ _ h; exact congrArg Prod.fst h),sum_div]
    calc
      _ = ∑ _i ∈ starts, 1/(2:ℚ)^(k-1) := by
        apply sum_congr rfl
        intro i hi
        have hc := classes_window (n:=n) (k:=k) (i:=i) (p:=1) (by decide)
          (by simpa using (show 1 ≤ k by omega)) (by simpa using hstart hi)
        simp only [mul_one] at hc
        rw [hc,scaled_power (by omega)]
      _ = _ := by simp [starts,div_eq_mul_inv]
  rw [← hsum,mean,first_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- A quantitative relative mean-square concentration bound at every n >= 2k. -/
theorem relative_variance (n k : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    cov n k k / (mean n k)^2 ≤ (96*(k:ℚ)*((2:ℚ)^(k-1))^2)/n := by
  have mb := mean_lower n k hk (by omega)
  have nc : (n:ℚ) ≤ 2*((n-k+1:ℕ):ℚ) := by exact_mod_cast (show n ≤ 2*(n-k+1) by omega)
  let z : ℚ := 2^(k-1)
  have hz : 0 < z := by dsimp [z]; positivity
  change _ / z ≤ _ at mb
  have hm : (n:ℚ) ≤ 2*z*mean n k := by
    have := (div_le_iff₀ hz).mp mb; linarith
  have hnq : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hmq : 0 < mean n k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*z by positivity) h
    linarith
  have upper := covariance_upper n k k hk hk
  have sq : (n:ℚ)^2 ≤ (2*z*mean n k)^2 := by gcongr
  change cov n k k / (mean n k)^2 ≤ (96*(k:ℚ)*z^2)/n
  rw [div_le_div_iff₀ (by positivity) hnq]
  calc
    _ ≤ (12*((k:ℚ)+k)*n)*n := mul_le_mul_of_nonneg_right upper hnq.le
    _ = (24*(k:ℚ))*(n:ℚ)^2 := by ring
    _ ≤ (24*(k:ℚ))*(2*z*mean n k)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = _ := by ring

private lemma geometric_mass (n : ℕ) : (∑ p ∈ Icc 1 n, 1/(2:ℚ)^p) ≤ 1 := by
  have h (m : ℕ) : (∑ p ∈ Icc 1 m, 1/(2:ℚ)^p)+1/2^m=1 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      apply Eq.trans _ ih
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),pow_succ]; ring
  have := h n
  have : 0 ≤ 1/(2:ℚ)^n := by positivity
  linarith

lemma mean_upper (n k : ℕ) (hk : 2 ≤ k) : mean n k ≤ n := by
  unfold mean
  rw [first_sum,sum_div]
  simp only [windows,sum_filter,sum_product]
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℚ) := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (geometric_mass n)
      apply sum_le_sum
      intro p hp
      split
      · rename_i h
        have ppos := (mem_Icc.mp hp).1
        have htw := Nat.mul_le_mul_right p hk
        have hsingle := classes_window ppos (show p ≤ k*p by omega) h
        rw [hsingle,scaled_power (by omega)]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      · positivity
    _ = _ := by simp

/-- Each entry is comparable to the expected number of k-th powers for fixed k and l. -/
theorem comparable_to_mean (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ c C : ℚ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2*max k l ≤ n →
      c*mean n k ≤ cov n k l ∧ cov n k l ≤ C*mean n k := by
  obtain ⟨c,C,hc,hC,H⟩ := linear_growth k l hk hl
  refine ⟨c,C*(2*(2:ℚ)^(k-1)),hc,by positivity,?_⟩
  intro n hn
  have hk' := le_max_left k l
  have mb := mean_lower n k hk (by omega)
  have cnt : (n:ℚ) ≤ 2*((n-k+1:ℕ):ℚ) := by exact_mod_cast (show n ≤ 2*(n-k+1) by omega)
  have low := (div_le_iff₀ (by positivity)).mp mb
  refine ⟨(mul_le_mul_of_nonneg_left (mean_upper n k hk) hc.le).trans (H n hn).1,?_⟩
  calc
    _ ≤ C*n := (H n hn).2
    _ ≤ C*(2*(2:ℚ)^(k-1)*mean n k) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    _ = _ := by ring

end
end WordCovariance

#print axioms WordCovariance.covariance_graph

#print axioms WordCovariance.covariance_nonneg

#print axioms WordCovariance.covariance_lower

#print axioms WordCovariance.covariance_upper

#print axioms WordCovariance.linear_growth
#print axioms WordCovariance.relative_variance

#print axioms WordCovariance.comparable_to_mean
