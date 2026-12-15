import P23.Shores

/-! Evaluate the sum over two fixed side sizes, using only antichains
on the first side. -/
namespace P23.SPO
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] (P : SPO α)

def maxima (R : Finset α) := R \ P.reversed.upper R

theorem maxima_ac (R : Finset α) : P.IsAntichain (P.maxima R) := by
  intro x hx y hy
  apply Bool.eq_false_iff.mpr
  intro h
  exact (mem_sdiff.mp hx).2 (P.reversed.above.mpr ⟨y,(mem_sdiff.mp hy).1,h⟩)

theorem dominates (R : Finset α) {x : α} (hx : x ∈ R) :
    x ∈ P.maxima R ∨ x ∈ P.reversed.upper (P.maxima R) := by
  revert hx
  refine P.reversed.wellFounded.induction
    (C := fun a => a ∈ R → a ∈ P.maxima R ∨ a ∈ P.reversed.upper (P.maxima R)) x ?_
  intro a ih ha
  by_cases h : a ∈ P.reversed.upper R
  · obtain ⟨b,hb,hab⟩ := P.reversed.above.mp h
    right
    rcases ih b hab hb with hm|he
    · exact P.reversed.above.mpr ⟨b,hm,hab⟩
    obtain ⟨c,hc,hbc⟩ := P.reversed.above.mp he
    exact P.reversed.above.mpr ⟨c,hc,P.trans a b c hab hbc⟩
  · exact Or.inl (mem_sdiff.mpr ⟨ha,h⟩)

theorem maxima_eq {M D : Finset α} (ac : P.IsAntichain M)
    (hd : D ⊆ P.reversed.upper M) : P.maxima (D ∪ M) = M := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    rcases mem_union.mp u with h|h
    · obtain ⟨a,ha,hxa⟩ := P.reversed.above.mp (hd h)
      exact False.elim (v (P.reversed.above.mpr ⟨a,mem_union_right _ ha,hxa⟩))
    exact h
  · intro hx
    refine mem_sdiff.mpr ⟨mem_union_right _ hx,?_⟩
    intro e
    obtain ⟨y,hy,hxy⟩ := P.reversed.above.mp e
    rcases mem_union.mp hy with u|u
    · obtain ⟨a,ha,hya⟩ := P.reversed.above.mp (hd u)
      exact Bool.false_ne_true ((ac x hx a ha).symm.trans (P.trans x y a hxy hya))
    · exact Bool.false_ne_true ((ac x hx y u).symm.trans hxy)

omit [DecidableEq α] in
theorem below_disjoint {M : Finset α} (ac : P.IsAntichain M) :
    Disjoint (P.reversed.upper M) M := by
  rw [disjoint_left]
  intro a ha h
  obtain ⟨x,hx,hax⟩ := P.reversed.above.mp ha
  exact Bool.false_ne_true ((ac a h x hx).symm.trans hax)

theorem upper_frontier {R S : Finset α} (hs : S ⊆ P.maxima R) :
    Disjoint (P.upper S) R := by
  rw [disjoint_left]
  intro x hx hr
  obtain ⟨y,hy,hyx⟩ := P.above.mp hx
  exact (mem_sdiff.mp (hs hy)).2 (P.reversed.above.mpr ⟨x,hr,hyx⟩)

private theorem absorb {x y : α} (h : P.lt x y = true) (S : Finset α) :
    P.upper (insert x (insert y S)) = P.upper (insert x S) := by
  ext z
  rw [P.above,P.above]
  constructor
  · rintro ⟨a,ha,he⟩
    rcases mem_insert.mp ha with rfl|hy
    · exact ⟨_,mem_insert_self ..,he⟩
    rcases mem_insert.mp hy with rfl|hs
    · exact ⟨_,mem_insert_self ..,P.trans _ _ _ h he⟩
    · exact ⟨_,mem_insert_of_mem hs,he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨a,insert_subset_insert x (subset_insert y S) ha,he⟩

/-- The alternating sum discards every point below a retained member.
The weight F depends only on the upper union. -/
theorem only_maxima (r : ℕ) (F : Finset α → ℤ) (M D : Finset α)
    (ac : P.IsAntichain M) (hd : D ⊆ P.reversed.upper M) (hsize : (D ∪ M).card ≤ r) :
    (∑ S ∈ (D ∪ M).powerset, (-1 : ℤ)^(r-S.card) * F (P.upper S)) =
      ∑ S ∈ M.powerset, (-1 : ℤ)^(r-S.card) * F (P.upper S) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    obtain ⟨hx',hd'⟩ := insert_subset_iff.mp hd
    have hn : x ∉ D ∪ M := by
      simp only [mem_union, hx, false_or]
      exact disjoint_left.mp (P.below_disjoint ac) hx'
    obtain ⟨y,hy,hxy⟩ := P.reversed.above.mp hx'
    have hy' : y ∈ D ∪ M := mem_union_right _ hy
    rw [insert_union,card_insert_of_notMem hn] at hsize
    rw [insert_union, sum_powerset_insert hn, ih hd' (by omega), add_eq_left]
    let V := (D ∪ M).erase y
    have e : D ∪ M = insert y V := (insert_erase hy').symm
    rw [e, sum_powerset_insert (show y ∉ V by simp [V]), ← sum_add_distrib]
    apply sum_eq_zero
    intro S hS
    have hs := mem_powerset.mp hS
    have yn : y ∉ S := fun h => notMem_erase y _ (hs h)
    have xs : x ∉ S := fun h => hn (mem_of_mem_erase (hs h))
    have xs' : x ∉ insert y S := fun h => hn (e.symm ▸ insert_subset_insert y hs h)
    have hcard := card_le_card hs
    have ev : V.card + 1 = (D ∪ M).card := card_erase_add_one hy'
    rw [P.absorb hxy, card_insert_of_notMem xs, card_insert_of_notMem xs',
        card_insert_of_notMem yn, show r-(S.card+1) = r-(S.card+1+1)+1 by omega, pow_succ]
    ring

def onSize (r b : ℕ) : ℤ :=
  ∑ R ∈ (univ : Finset α).powersetCard r, ∑ B ∈ (univ : Finset α).powersetCard b,
    if Disjoint R B then P.shore R B else 0

theorem reverse_size (r b : ℕ) : P.onSize r b = P.reversed.onSize b r := by
  rw [onSize,onSize,sum_comm]
  refine sum_congr rfl fun B _ => sum_congr rfl fun R _ => ?_
  simp only [P.shore_reverse R B, show Disjoint R B ↔ Disjoint B R from disjoint_comm]

private theorem choose_other (U R : Finset α) (b : ℕ) :
    (∑ B ∈ (univ : Finset α).powersetCard b,
       if Disjoint R B then (if B ⊆ U then (-1 : ℤ)^B.card else 0) else 0) =
       (-1 : ℤ)^b * ((U \ R).card.choose b : ℤ) := by
  let F (B : Finset α) := if Disjoint R B then
    (if B ⊆ U then (-1 : ℤ)^B.card else 0) else 0
  have hsub : (U \ R).powersetCard b ⊆ (univ : Finset α).powersetCard b := by
    intro B hB
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hB).2⟩
  calc
    _ = ∑ B ∈ (U \ R).powersetCard b, F B := by
      symm
      apply sum_subset hsub
      intro B hB h
      unfold F
      split_ifs with hd hs
      · exfalso
        exact h (mem_powersetCard.mpr ⟨fun _ hx =>
          mem_sdiff.mpr ⟨hs hx,disjoint_right.mp hd hx⟩,(mem_powersetCard.mp hB).2⟩)
      all_goals rfl
    _ = ∑ _ ∈ (U \ R).powersetCard b, (-1 : ℤ)^b := by
      refine sum_congr rfl fun B hB => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
      have d : Disjoint R B := disjoint_right.mpr fun _ hx => (mem_sdiff.mp (hs hx)).2
      have h : B ⊆ U := hs.trans sdiff_subset
      simp [F,d,h,hc]
    _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

private theorem lower_rest (R : Finset α) :
    R \ P.maxima R ⊆ P.reversed.upper (P.maxima R) := by
  intro x hx
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  exact (P.dominates R hr).resolve_left hn

def weight (r b : ℕ) (M : Finset α) : ℤ :=
  ∑ S ∈ M.powerset.erase ∅, (-1 : ℤ)^(r-S.card+b) * ((P.upper S).card.choose b : ℤ)

theorem at_first (R : Finset α) {b : ℕ} (hb : 0 < b) :
    (∑ B ∈ (univ : Finset α).powersetCard b,
      if Disjoint R B then P.shore R B else 0) = P.weight R.card b (P.maxima R) := by
  let F (U : Finset α) : ℤ := (-1 : ℤ)^b * ((U \ R).card.choose b : ℤ)
  have er := sdiff_union_of_subset (show P.maxima R ⊆ R from sdiff_subset)
  have h := P.only_maxima R.card F _ _ (P.maxima_ac R) (P.lower_rest R) (by rw [er])
  rw [er] at h
  calc
    _ = ∑ B ∈ (univ : Finset α).powersetCard b, ∑ S ∈ R.powerset,
       (-1 : ℤ)^(R.card-S.card) *
       (if Disjoint R B then (if B ⊆ P.upper S then (-1 : ℤ)^B.card else 0) else 0) := by
      refine sum_congr rfl fun B _ => ?_
      by_cases d : Disjoint R B
      · simp only [d,ite_true]
        rfl
      · simp [d]
    _ = ∑ S ∈ R.powerset, (-1 : ℤ)^(R.card-S.card) * F (P.upper S) := by
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sum, choose_other]
    _ = _ := by
      rw [h,weight, ← sum_erase_add _ _ (show ∅ ∈ (P.maxima R).powerset by simp)]
      have he : P.upper ∅ = ∅ := by ext; simp [upper]
      simp only [he, F, empty_sdiff, card_empty, Nat.choose_eq_zero_of_lt hb,
        Nat.cast_zero, mul_zero, add_zero]
      refine sum_congr rfl fun S hS => ?_
      have hd := P.upper_frontier (mem_powerset.mp (mem_of_mem_erase hS))
      rw [sdiff_eq_self_of_disjoint hd,pow_add,mul_assoc]

private theorem by_frontier (r : ℕ) (M : Finset α) (hr : M.card ≤ r)
    (ac : P.IsAntichain M) (f : Finset α → ℤ) :
    (∑ R ∈ (univ : Finset α).powersetCard r with P.maxima R = M, f (P.maxima R)) =
      ((P.reversed.upper M).card.choose (r-M.card) : ℤ) * f M := by
  calc
    _ = ∑ _ ∈ (P.reversed.upper M).powersetCard (r-M.card), f M := by
      refine sum_bij' (fun R _ => R \ M) (fun D _ => D ∪ M) ?_ ?_ ?_ ?_ ?_
      · intro R hR
        obtain ⟨hs,rfl⟩ := mem_filter.mp hR
        exact mem_powersetCard.mpr ⟨P.lower_rest R,by
          rw [card_sdiff_of_subset (show P.maxima R ⊆ R from sdiff_subset),
            (mem_powersetCard.mp hs).2]⟩
      · intro D hD
        obtain ⟨hd,hc⟩ := mem_powersetCard.mp hD
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,P.maxima_eq ac hd⟩
        rw [card_union_of_disjoint (Disjoint.mono_left hd (P.below_disjoint ac)),hc]
        omega
      · intro R hR
        rw [← (mem_filter.mp hR).2]
        exact sdiff_union_of_subset sdiff_subset
      · intro D hD
        have h := Disjoint.mono_left (mem_powersetCard.mp hD).1 (P.below_disjoint ac)
        rw [union_comm,union_sdiff_cancel_left h.symm]
      · intro R hR
        rw [(mem_filter.mp hR).2]
    _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]

theorem evaluate_size {r b : ℕ} (hr : 0 < r) (hb : 0 < b) :
    P.onSize r b = P.upTerm r b := by
  let T := (univ : Finset α).powersetCard r
  have valid (R) (hR : R ∈ T) : (P.maxima R).card ∈ Icc 1 r := by
    have hc := (mem_powersetCard.mp hR).2
    apply mem_Icc.mpr
    constructor
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
      apply card_pos.mpr
      rcases P.dominates R hx with h|h
      · exact ⟨x,h⟩
      · obtain ⟨a,ha,_⟩ := P.reversed.above.mp h
        exact ⟨a,ha⟩
    · exact (card_le_card (show P.maxima R ⊆ R from sdiff_subset)).trans hc.le
  calc
    _ = ∑ R ∈ T, P.weight r b (P.maxima R) := by
      refine sum_congr rfl fun R hR => ?_
      rw [P.at_first R hb, (mem_powersetCard.mp hR).2]
    _ = ∑ j ∈ Icc 1 r, ∑ R ∈ T with (P.maxima R).card = j,
          P.weight r b (P.maxima R) :=
      (sum_fiberwise_of_maps_to (g := fun R => (P.maxima R).card) valid _).symm
    _ = _ := by
      unfold upTerm
      refine sum_congr rfl fun j hj => ?_
      let V := T.filter (fun R => (P.maxima R).card = j)
      have h : ∀ R ∈ V, P.maxima R ∈ P.ac j := fun R hR =>
        P.mem_ac.mpr ⟨(mem_filter.mp hR).2,P.maxima_ac R⟩
      rw [← sum_fiberwise_of_maps_to h]
      refine sum_congr rfl fun M hM => ?_
      obtain ⟨hc,ac⟩ := P.mem_ac.mp hM
      have same : V.filter (fun R => P.maxima R = M) = T.filter (fun R => P.maxima R = M) := by
        ext R
        simp only [V,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
          ⟨⟨h.1,by rw [h.2,hc]⟩,h.2⟩⟩
      rw [same,P.by_frontier r M (hc.trans_le (mem_Icc.mp hj).2) ac (P.weight r b),hc]
      rfl

/-- Pair the two orientations by the smaller size, keeping a tie once. -/
private theorem triangle {m n : ℕ} (hm : m ≤ n) (f : ℕ → ℕ → ℤ)
    (h0 : ∀ k, 0 < k → f 0 k = 0 ∧ f k 0 = 0)
    (hout : ∀ i j, m < i + j → f i j = 0) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j) =
    f 0 0 + ∑ i ∈ Icc 1 (m/2), ∑ j ∈ Icc i (m-i), (f i j + if i < j then f j i else 0) := by
  let A (i j : ℕ) := if i ≤ j then f i j else 0
  let B (i j : ℕ) := if j < i then f i j else 0
  let C (i j : ℕ) := A i j + B j i
  have e : ∀ i j, f i j = A i j + B i j := by
    intro i j
    unfold A B
    split_ifs <;> omega
  have z : (∑ j ∈ range (n+1), C 0 j) = f 0 0 := by
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [C,A,B]
    · intro j _ hj
      obtain ⟨h₁,h₂⟩ := h0 j (by omega)
      simp [C,A,B,h₁,h₂]
  have hz : ∀ i j, (j < i ∨ m < i+j) → C i j = 0 := by
    intro i j h
    by_cases hn : j < i
    · simp [C,A,B,not_le.mpr hn,not_lt.mpr hn.le]
    have hm' : m < i+j := h.resolve_left hn
    simp [C,A,B,hout i j hm',hout j i (by omega)]
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (A i j + B i j) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), C i j := by
      unfold C
      simp only [sum_add_distrib]
      rw [sum_comm (f := B)]
    _ = _ := by
      rw [← sum_erase_add _ _ (show 0 ∈ range (n+1) by simp), z, add_comm]
      congr 1
      have hi : Icc 1 (m/2) ⊆ (range (n+1)).erase 0 := by
        intro i h
        simp only [mem_Icc,mem_erase,mem_range] at *
        omega
      have e' : (∑ i ∈ Icc 1 (m/2), ∑ j ∈ range (n+1), C i j) =
          ∑ i ∈ (range (n+1)).erase 0, ∑ j ∈ range (n+1), C i j := by
        apply sum_subset hi
        intro i h h'
        apply sum_eq_zero
        intro j _
        simp only [mem_erase,mem_range,mem_Icc] at h h'
        exact hz i j (by omega)
      rw [← e']
      refine sum_congr rfl fun i h => ?_
      have hj : Icc i (m-i) ⊆ range (n+1) := by
        intro j h'
        rw [mem_range]
        exact Nat.lt_succ_of_le ((mem_Icc.mp h').2.trans ((Nat.sub_le _ _).trans hm))
      calc
        _ = ∑ j ∈ Icc i (m-i), C i j := by
          symm
          apply sum_subset hj
          intro j _ h'
          simp only [mem_Icc] at h'
          exact hz i j (by omega)
        _ = _ := by
          refine sum_congr rfl fun j hj' => ?_
          simp [C,A,B,(mem_Icc.mp hj').1]

private theorem count_containing (K : Finset α) {m : ℕ} (h : K.card ≤ m) (w : ℤ) :
    (∑ T ∈ (univ : Finset α).powersetCard m, if K ⊆ T then w else 0) =
      ((Fintype.card α - K.card).choose (m-K.card) : ℤ) * w := by
  rw [← sum_filter]
  calc
    _ = ∑ _ ∈ ((univ : Finset α) \ K).powersetCard (m-K.card), w := by
      refine sum_bij' (fun T _ => T \ K) (fun D _ => D ∪ K) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨hs,hk⟩ := mem_filter.mp hT
        obtain ⟨ht,hc⟩ := mem_powersetCard.mp hs
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ht Subset.rfl,by rw [card_sdiff_of_subset hk,hc]⟩
      · intro D hD
        obtain ⟨hd,hc⟩ := mem_powersetCard.mp hD
        have hdis : Disjoint D K := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hd hx)).2
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,subset_union_right⟩
        rw [card_union_of_disjoint hdis,hc,Nat.sub_add_cancel h]
      · intro T hT
        exact sdiff_union_of_subset (mem_filter.mp hT).2
      · intro D hD
        have hdis : Disjoint D K := disjoint_left.mpr fun _ hx =>
          (mem_sdiff.mp ((mem_powersetCard.mp hD).1 hx)).2
        rw [union_comm, union_sdiff_cancel_left hdis.symm]
      · intros; rfl
    _ = _ := by
      rw [sum_const,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,nsmul_eq_mul]

private theorem sum_subsets (T : Finset α) (f : Finset α → ℤ) :
    (∑ R ∈ T.powerset, f R) =
      ∑ R ∈ (univ : Finset α).powerset, if R ⊆ T then f R else 0 := by
  rw [← sum_filter]
  have e : (univ : Finset α).powerset.filter (fun R => R ⊆ T) = T.powerset := by
    ext; simp
  rw [e]

private def coefficient (n m r b : ℕ) : ℤ :=
  if r + b ≤ m then ((n-r-b).choose (m-r-b) : ℤ) else 0

private theorem each_pair (R B : Finset α) (m : ℕ) :
    (∑ T ∈ (univ : Finset α).powersetCard m,
      if R ⊆ T then (if B ⊆ T then (if Disjoint R B then P.shore R B else 0) else 0) else 0) =
      coefficient (Fintype.card α) m R.card B.card * (if Disjoint R B then P.shore R B else 0) := by
  by_cases hd : Disjoint R B
  · simp only [hd,ite_true]
    have card := card_union_of_disjoint hd
    by_cases h : R.card+B.card ≤ m
    · rw [coefficient,ite_eq_left h]
      have e := count_containing (R ∪ B) (card.trans_le h) (P.shore R B)
      rw [card,← Nat.sub_sub,← Nat.sub_sub] at e
      simp only [union_subset_iff, ite_and] at e
      exact e
    rw [coefficient, ite_eq_right h,zero_mul]
    refine sum_eq_zero fun T hT => ?_
    split_ifs with hr hb
    · have ht := card_le_card (union_subset hr hb)
      rw [card, (mem_powersetCard.mp hT).2] at ht
      exact (h ht).elim
    all_goals rfl
  · simp [hd]

private theorem both_sizes (m : ℕ) :
   ((P.ac m).card : ℤ) =
      ∑ r ∈ range (Fintype.card α + 1), ∑ b ∈ range (Fintype.card α + 1),
        coefficient (Fintype.card α) m r b * P.onSize r b := by
  let U := (univ : Finset α)
  let X (T R B : Finset α) : ℤ :=
    if R ⊆ T then (if B ⊆ T then (if Disjoint R B then P.shore R B else 0) else 0) else 0
  calc
    _ = ∑ T ∈ U.powersetCard m, if P.IsAntichain T then (1 : ℤ) else 0 := by
      rw [sum_boole]; rfl
    _ = ∑ T ∈ U.powersetCard m, ∑ R ∈ U.powerset, ∑ B ∈ U.powerset, X T R B := by
      refine sum_congr rfl fun T _ => ?_
      rw [← P.shore_indicator, sum_subsets]
      refine sum_congr rfl fun R _ => ?_
      by_cases h : R ⊆ T
      · simp only [X,h,ite_true]
        exact sum_subsets T _
      · simp [X,h]
    _ = ∑ R ∈ U.powerset, ∑ B ∈ U.powerset,
          coefficient (Fintype.card α) m R.card B.card *
            (if Disjoint R B then P.shore R B else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun B _ => P.each_pair R B m
    _ = _ := by
      rw [sum_powerset,show U.card = Fintype.card α from card_univ]
      refine sum_congr rfl fun r _ => ?_
      simp_rw [sum_powerset U,show U.card = Fintype.card α from card_univ]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [onSize,mul_sum]
      refine sum_congr rfl fun R hR => ?_
      rw [mul_sum]
      refine sum_congr rfl fun B hB => ?_
      rw [(mem_powersetCard.mp hR).2,(mem_powersetCard.mp hB).2]

private theorem empty_first (b : ℕ) :
    P.onSize 0 b = if b = 0 then 1 else 0 := by
  rw [onSize,powersetCard_zero,sum_singleton]
  by_cases he : b = 0
  · subst b
    simp only [powersetCard_zero,sum_singleton,disjoint_empty_left,ite_true]
    rw [shore,powerset_empty,sum_singleton]
    change (-1 : ℤ)^(0-0) * (if (∅ : Finset α) ⊆ P.upper ∅ then (-1 : ℤ)^0 else 0) = 1
    simp
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro B hB
  rw [ite_eq_left (disjoint_empty_left _), shore,powerset_empty,sum_singleton]
  have h : ¬ B ⊆ P.upper ∅ := by
    intro u
    have e : P.upper ∅ = ∅ := by ext; simp [upper]
    rw [e] at u
    apply he
    rw [← (mem_powersetCard.mp hB).2, subset_empty.mp u,card_empty]
  change _ * (if B ⊆ P.upper ∅ then (-1 : ℤ)^B.card else 0) = 0
  rw [ite_eq_right h,mul_zero]

theorem expansion : P.expansionStatement := by
  intro m hm
  rw [P.both_sizes]
  let n := Fintype.card α
  let f (r b : ℕ) := coefficient n m r b * P.onSize r b
  have h0 : ∀ k, 0 < k → f 0 k = 0 ∧ f k 0 = 0 := by
    intro k hk
    simp [f,P.reverse_size k 0,empty_first,hk.ne']
  have ho : ∀ i j, m < i + j → f i j = 0 := by
    intro i j h
    simp [f,coefficient,not_le.mpr h]
  rw [triangle hm f h0 ho]
  unfold expanded
  dsimp only
  have he : f 0 0 = ((Fintype.card α).choose m : ℤ) := by
    simp [f,n,coefficient,P.empty_first]
  rw [he]
  congr 1
  refine sum_congr rfl fun r hr => sum_congr rfl fun b hb => ?_
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  have e : coefficient n m b r = coefficient n m r b := by
    simp only [coefficient,Nat.sub_sub,add_comm b r]
  unfold f
  rw [e, P.evaluate_size hr₁ (hr₁.trans hb₁),P.reverse_size b r,
    P.reversed.evaluate_size hr₁ (hr₁.trans hb₁),coefficient,ite_eq_left (show r+b ≤ m by omega)]
  split <;> ring

#print axioms expansion

#print axioms evaluate_size

#print axioms only_maxima
#print axioms at_first
end P23.SPO
