import P23.Maxima

/-! A statistic of an order is k-local if it is a sum of functions of
the comparisons incident to at most k labeled roots at a time. -/
namespace P23.SPO
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

def AgreeAt (R : Finset α) (P Q : SPO α) :=
  ∀ a b, a ∈ R ∨ b ∈ R → P.lt a b = Q.lt a b

def Local (k : ℕ) (F : SPO α → ℤ) :=
  ∃ w : Finset α → SPO α → ℤ,
    (∀ R P Q, AgreeAt R P Q → w R P = w R Q) ∧
    ∀ P, F P = ∑ R : Finset α with R.card ≤ k, w R P

variable (X Y : Finset α) (d : Disjoint X Y)

private def grid (d : Disjoint X Y) (E : Finset (α × α)) : SPO α where
  lt a b := decide (a ∈ X ∧ b ∈ Y ∧ (a,b) ∈ E)
  irrefl a := by
    simp only [decide_eq_false_iff_not]
    exact fun ⟨hx,hy,_⟩ => disjoint_left.mp d hx hy
  trans a b c h h' := by
    simp only [decide_eq_true_eq] at h h'
    exact (disjoint_left.mp d h'.1 h.2.1).elim

private def alternating (d : Disjoint X Y) (F : SPO α → ℤ) : ℤ :=
  ∑ E : Finset (α × α), (-1 : ℤ)^E.card *
    (if E ⊆ X ×ˢ Y then F (grid X Y d E) else 0)

include d in
private theorem invisible (F : SPO α → ℤ) (x y : α) (hx : x ∈ X) (hy : y ∈ Y)
    (hF : ∀ P Q : SPO α, (∀ a b, (a,b) ≠ (x,y) → P.lt a b = Q.lt a b) → F P = F Q) :
    alternating X Y d F = 0 := by
  unfold alternating
  apply signed_cube _ (x,y)
  intro E
  have unchanged (a b : α) (hne : (a,b) ≠ (x,y)) :
      (a,b) ∈ toggle (x,y) E ↔ (a,b) ∈ E := by
    by_cases h : (x,y) ∈ E <;> simp [toggle,h,hne]
  have keep : toggle (x,y) E ⊆ X ×ˢ Y ↔ E ⊆ X ×ˢ Y := by
    constructor
    · intro h
      rintro ⟨a,b⟩ h'
      by_cases q : (a,b) = (x,y)
      · rw [q]; exact mk_mem_product hx hy
      exact h ((unchanged a b q).mpr h')
    · intro h
      rintro ⟨a,b⟩ h'
      by_cases q : (a,b) = (x,y)
      · rw [q]; exact mk_mem_product hx hy
      exact h ((unchanged a b q).mp h')
  simp only [keep]
  split
  · exact hF _ _ (by intro a b h; simp only [grid,unchanged a b h])
  · rfl

include d in
private theorem kills_local {k : ℕ} (hx : k < X.card) (hy : k < Y.card)
    {F : SPO α → ℤ} (hF : Local k F) : alternating X Y d F = 0 := by
  obtain ⟨w,hw,h⟩ := hF
  calc
    _ = ∑ R : Finset α with R.card ≤ k, alternating X Y d (w R) := by
      unfold alternating
      rw [sum_comm]
      refine sum_congr rfl fun E _ => ?_
      split_ifs
      · rw [h,mul_sum]
      · simp
    _ = 0 := by
      refine sum_eq_zero fun R hR => ?_
      have le := (mem_filter.mp hR).2
      obtain ⟨x,hx',hnx⟩ := Finset.not_subset.mp (show ¬ X ⊆ R from
        fun h => (hx.not_ge ((card_le_card h).trans le)))
      obtain ⟨y,hy',hny⟩ := Finset.not_subset.mp (show ¬ Y ⊆ R from
        fun h => (hy.not_ge ((card_le_card h).trans le)))
      apply invisible X Y d _ x y hx' hy'
      intro P Q e
      apply hw
      intro a b ha
      apply e
      rintro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ha.elim hnx hny

include d in
private theorem grid_indicator (hx : X.Nonempty) (hy : Y.Nonempty) (T : Finset α) :
    alternating X Y d (fun P => if P.IsAntichain T then 1 else 0) =
      if X ⊆ T ∧ Y ⊆ T then 1 else 0 := by
  by_cases h : X ⊆ T ∧ Y ⊆ T
  · rw [ite_eq_left h,alternating,sum_eq_single_of_mem ∅ (mem_univ _)]
    · have hem : (grid X Y d ∅).IsAntichain T := by simp [IsAntichain,grid]
      simp [hem]
    · intro E _ hn
      by_cases hE : E ⊆ X ×ˢ Y
      · obtain ⟨⟨a,b⟩,he⟩ := nonempty_iff_ne_empty.mpr hn
        obtain ⟨ha,hb⟩ := mem_product.mp (hE he)
        have na : ¬ (grid X Y d E).IsAntichain T := by
          intro ac
          have u := ac a (h.1 ha) b (h.2 hb)
          change decide (a ∈ X ∧ b ∈ Y ∧ (a,b) ∈ E) = false at u
          simp [show a ∈ X from ha,show b ∈ Y from hb,he] at u
        simp [hE,na]
      · simp [hE]
  rw [ite_eq_right h]
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ X, ∃ b ∈ Y, ¬(a ∈ T ∧ b ∈ T) := by
    by_contra! h'
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact h ⟨fun x he => (h' x he b hb).1,fun y he => (h' a ha y he).2⟩
  apply invisible X Y d _ a b ha hb
  intro P Q e
  have same : P.IsAntichain T ↔ Q.IsAntichain T := by
    have rel (x) (hx : x ∈ T) (y) (hy : y ∈ T) : P.lt x y = Q.lt x y := by
      apply e
      intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hab ⟨hx,hy⟩
    constructor <;> intro ac x hx y hy
    · rw [← rel x hx y hy]; exact ac x hx y hy
    · rw [rel x hx y hy]; exact ac x hx y hy
  simp only [same]

theorem locality_obstruction {m k : ℕ} (h : 2*k+2 ≤ m) (hm : m ≤ Fintype.card α) :
    ¬ Local k (fun P : SPO α => ((P.ac m).card : ℤ)) := by
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := m) (by simpa)
  obtain ⟨X,hx,hcx⟩ := exists_subset_card_eq (s := T) (n := k+1) (by omega)
  obtain ⟨Y,hy,hcy⟩ := exists_subset_card_eq (s := T \ X) (n := k+1)
    (by rw [card_sdiff_of_subset hx]; omega)
  have d : Disjoint X Y := disjoint_right.mpr fun _ u => (mem_sdiff.mp (hy u)).2
  intro hf
  have e := kills_local X Y d (by omega : k < X.card) (by omega) hf
  let sets := (univ : Finset α).powersetCard m
  have z : alternating X Y d (fun P => ((P.ac m).card : ℤ)) =
      ∑ R ∈ sets, (if X ⊆ R ∧ Y ⊆ R then (1 : ℤ) else 0) := by
    simp_rw [← grid_indicator X Y d (card_pos.mp (by omega)) (card_pos.mp (by omega))]
    unfold alternating
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    split_ifs
    · rw [← mul_sum,sum_boole]; rfl
    · simp
  rw [e, sum_boole] at z
  have nz : (sets.filter fun R => X ⊆ R ∧ Y ⊆ R).Nonempty :=
    ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht⟩,hx,hy.trans sdiff_subset⟩⟩
  have := card_pos.mpr nz
  omega


variable {k : ℕ} {F G : SPO α → ℤ}

theorem Local.atom (R : Finset α) (hr : R.card ≤ k)
    (h : ∀ P Q, AgreeAt R P Q → F P = F Q) : Local k F := by
  refine ⟨fun S P => if S = R then F P else 0,?_,?_⟩
  · intro S P Q a
    by_cases hs : S = R
    · subst S; simp [h P Q a]
    · simp [hs]
  · intro P
    simp [hr]

theorem Local.const (v : ℤ) : Local k (fun _ : SPO α => v) :=
  Local.atom ∅ (by simp) (by intros; rfl)

theorem Local.add (h : Local k F) (g : Local k G) :
    Local k (fun P => F P + G P) := by
  obtain ⟨w,hw,hf⟩ := h
  obtain ⟨u,hu,hg⟩ := g
  refine ⟨fun S P => w S P + u S P,?_,?_⟩
  · intro S P Q a; dsimp only; rw [hw S P Q a,hu S P Q a]
  · intro P; dsimp only; rw [hf,hg,sum_add_distrib]

theorem Local.scale (v : ℤ) (h : Local k F) :
    Local k (fun P => v * F P) := by
  obtain ⟨w,hw,hf⟩ := h
  refine ⟨fun S P => v * w S P,?_,?_⟩
  · intro S P Q a; dsimp only; rw [hw S P Q a]
  · intro P; dsimp only; rw [hf,mul_sum]

theorem Local.sum {ι : Type} (I : Finset ι) (f : ι → SPO α → ℤ)
    (h : ∀ i ∈ I, Local k (f i)) : Local k (fun P => ∑ i ∈ I, f i P) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Local.const (k := k) (α := α) 0)
  | @insert i I hn ih =>
    simp only [sum_insert hn]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Fintype α] [DecidableEq α] in
theorem AgreeAt.reverse {M : Finset α} {P Q : SPO α} (h : AgreeAt M P Q) :
    AgreeAt M P.reversed Q.reversed :=
  fun a b e => h b a e.symm

omit [DecidableEq α] in
theorem AgreeAt.up {M S : Finset α} {P Q : SPO α} (h : AgreeAt M P Q) (hs : S ⊆ M) :
    P.upper S = Q.upper S := by
  ext x; rw [P.above,Q.above]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,(h a x (Or.inl (hs ha))).symm.trans e⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,(h a x (Or.inl (hs ha))).trans e⟩

omit [Fintype α] [DecidableEq α] in
theorem AgreeAt.antichain {M : Finset α} {P Q : SPO α} (h : AgreeAt M P Q) :
    P.IsAntichain M ↔ Q.IsAntichain M := by
  constructor <;> intro ac a ha b hb
  · rw [← h a b (Or.inl ha)]; exact ac a ha b hb
  · rw [h a b (Or.inl ha)]; exact ac a ha b hb

omit [DecidableEq α] in
theorem Local.reverse (h : Local k F) : Local k (fun P => F P.reversed) := by
  obtain ⟨w,hw,hf⟩ := h
  exact ⟨fun S P => w S P.reversed,fun S P Q h => hw S _ _ h.reverse,fun P => hf P.reversed⟩

theorem local_upTerm {r : ℕ} (b : ℕ) (hr : r ≤ k) :
    Local k (fun P : SPO α => P.upTerm r b) := by
  unfold upTerm ac
  simp only [sum_filter]
  apply Local.sum
  intro j hj
  apply Local.sum
  intro M hM
  apply Local.atom M (((mem_powersetCard.mp hM).2.trans_le (mem_Icc.mp hj).2).trans hr)
  intro P Q a
  simp only [a.antichain,a.reverse.up (Subset.rfl : M ⊆ M)]
  split
  · congr 1
    refine sum_congr rfl fun S hS => ?_
    rw [a.up (mem_powerset.mp (mem_of_mem_erase hS))]
  · rfl

theorem locality_iff {m : ℕ} (hm : m ≤ Fintype.card α) :
    Local k (fun P : SPO α => ((P.ac m).card : ℤ)) ↔ m ≤ 2*k+1 := by
  constructor
  · intro h
    by_contra e
    exact locality_obstruction (by omega) hm h
  · intro h
    have eq : (fun P : SPO α => ((P.ac m).card : ℤ)) = (fun P => P.expanded m) :=
      funext fun P => P.expansion m hm
    rw [eq]
    unfold expanded
    dsimp only
    apply Local.add (Local.const _)
    apply Local.sum
    intro r hr
    apply Local.sum
    intro b _
    apply Local.scale
    have g : Local k (fun P : SPO α => P.upTerm r b) :=
      local_upTerm b (by have := (mem_Icc.mp hr).2; omega)
    apply Local.add g
    by_cases e : r < b
    · simpa only [e,ite_true] using g.reverse
    · simpa only [e,ite_false] using (Local.const (α := α) (k := k) 0)

#print axioms locality_iff

#print axioms locality_obstruction
end P23.SPO
