import P23.Expansion

/-! Two disjoint shores on a fixed set of labels. The antichain
indicator follows by changing summation order, without constructing
a transitive closure or naming its covers. -/
namespace P23.SPO
open Finset
variable {α : Type} [DecidableEq α]

private theorem toggle_closed {T : Finset α} (x : α) (hx : x ∈ T)
    {S : Finset α} (hs : S ⊆ T) : toggle x S ⊆ T := by
  by_cases h : x ∈ S
  · simpa [toggle,h] using (erase_subset x S).trans hs
  · simpa [toggle,h] using (insert_subset hx hs)

private theorem power_cancel (T : Finset α) (x : α) (hx : x ∈ T)
    (F : Finset α → ℤ) (h : ∀ S ⊆ T, F (toggle x S) = F S) :
    ∑ S ∈ T.powerset, (-1 : ℤ)^S.card * F S = 0 := by
  apply sum_involution (fun S _ => toggle x S)
  · intro S hS
    rw [h S (mem_powerset.mp hS)]
    by_cases hi : x ∈ S
    · have hc : S.card = (S.erase x).card + 1 := (card_erase_add_one hi).symm
      rw [toggle, ite_eq_left hi, hc, pow_succ]
      ring
    · rw [toggle, ite_eq_right hi, card_insert_of_notMem hi, pow_succ]
      ring
  · intro S _ _ e
    have ht : x ∈ toggle x S ↔ x ∉ S := by by_cases hi : x ∈ S <;> simp [toggle,hi]
    rw [e] at ht
    tauto
  · intro S hS
    exact mem_powerset.mpr (toggle_closed x hx (mem_powerset.mp hS))
  · intro S _
    by_cases hi : x ∈ S
    · simp [toggle, hi, insert_erase hi]
    · simp [toggle, hi]

private theorem diff_sign {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ)^(a-b) = (-1 : ℤ)^a * (-1 : ℤ)^b := by
  rw [← pow_add, show a+b = (a-b)+2*b by omega, pow_add, pow_mul]
  simp

variable [Fintype α] (P : SPO α)

omit [DecidableEq α] in
theorem above {S : Finset α} {y : α} :
    y ∈ P.upper S ↔ ∃ x ∈ S, P.lt x y = true := by simp [upper]

private theorem cover_toggle {T S : Finset α} {x y : α}
    (hx : x ∈ T) (hxy : P.lt x y = true) :
    T \ toggle y S ⊆ P.upper (toggle y S) ↔ T \ S ⊆ P.upper S := by
  have ne : x ≠ y := by rintro rfl; simp [P.irrefl] at hxy
  have base : ∀ U : Finset α, T \ U ⊆ P.upper U →
      ∃ a ∈ U, P.lt a y = true ∧ a ≠ y := by
    intro U h
    by_cases hxu : x ∈ U
    · exact ⟨x,hxu,hxy,ne⟩
    obtain ⟨a,ha,hax⟩ := P.above.mp (h (mem_sdiff.mpr ⟨hx,hxu⟩))
    have hay := P.trans a x y hax hxy
    exact ⟨a,ha,hay,by rintro rfl; simp [P.irrefl] at hay⟩
  have transport : ∀ U V : Finset α, (∀ z, z ≠ y → (z ∈ U ↔ z ∈ V)) →
      T \ U ⊆ P.upper U → T \ V ⊆ P.upper V := by
    intro U V e h z hz
    obtain ⟨a,ha,hay,hne⟩ := base U h
    have hav := (e a hne).mp ha
    obtain ⟨ht,hv⟩ := mem_sdiff.mp hz
    by_cases hy : z = y
    · subst z; exact P.above.mpr ⟨a,hav,hay⟩
    obtain ⟨b,hb,hbz⟩ := P.above.mp (h (mem_sdiff.mpr ⟨ht,mt (e z hy).mp hv⟩))
    by_cases hby : b = y
    · subst b; exact P.above.mpr ⟨a,hav,P.trans _ _ _ hay hbz⟩
    · exact P.above.mpr ⟨b,(e b hby).mp hb,hbz⟩
  have same : ∀ z, z ≠ y → (z ∈ toggle y S ↔ z ∈ S) := by
    intro z hz; by_cases h : y ∈ S <;> simp [toggle,h,hz]
  exact ⟨transport _ _ same,transport _ _ (fun z hz => (same z hz).symm)⟩

theorem cover_indicator (T : Finset α) :
    (∑ S ∈ T.powerset, if T \ S ⊆ P.upper S then (-1 : ℤ)^(T \ S).card else 0) =
      if P.IsAntichain T then 1 else 0 := by
  by_cases ac : P.IsAntichain T
  · rw [ite_eq_left ac, sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
    · simp
    · intro S hS hne
      apply ite_eq_right
      intro hc
      apply hne
      apply Subset.antisymm (mem_powerset.mp hS)
      intro y hy
      by_contra hn
      obtain ⟨x,hx,hxy⟩ := P.above.mp (hc (mem_sdiff.mpr ⟨hy,hn⟩))
      exact Bool.false_ne_true ((ac x (mem_powerset.mp hS hx) y hy).symm.trans hxy)
  rw [ite_eq_right ac]
  unfold IsAntichain at ac
  push Not at ac
  obtain ⟨x,hx,y,hy,hxy⟩ := ac
  have hxy' : P.lt x y = true := by simpa using hxy
  let F (S : Finset α) : ℤ := if T \ S ⊆ P.upper S then (-1 : ℤ)^T.card else 0
  calc
    _ = ∑ S ∈ T.powerset, (-1 : ℤ)^S.card * F S := by
      refine sum_congr rfl fun S hS => ?_
      have hs := mem_powerset.mp hS
      rw [card_sdiff_of_subset hs, diff_sign (card_le_card hs)]
      unfold F
      split <;> ring
    _ = 0 := power_cancel T y hy F (by
      intro S _
      unfold F
      simp only [P.cover_toggle hx hxy'])

private def bracket (R S B : Finset α) : ℤ :=
  if S ⊆ R ∧ Disjoint R B then (-1 : ℤ)^(R.card-S.card) else 0

private theorem interval {T S B : Finset α} (hs : S ⊆ T) (hb : B ⊆ T) :
    ∑ R ∈ T.powerset, bracket R S B = if B = T \ S then 1 else 0 := by
  by_cases h : B = T \ S
  · subst B
    rw [sum_eq_single_of_mem S (mem_powerset.mpr hs)]
    · simp [bracket,disjoint_left]; exact fun _ h _ => h
    · intro R hr hn
      unfold bracket
      apply ite_eq_right
      rintro ⟨hsr,hd⟩
      apply hn
      apply Subset.antisymm _ hsr
      intro z hz; by_contra hzs
      exact disjoint_left.mp hd hz (mem_sdiff.mpr ⟨mem_powerset.mp hr hz,hzs⟩)
  rw [ite_eq_right h]
  by_cases hd : Disjoint S B
  · have hbs : B ⊆ T \ S := fun _ hz =>
      mem_sdiff.mpr ⟨hb hz,disjoint_right.mp hd hz⟩
    obtain ⟨x,ht,hb'⟩ := Finset.not_subset.mp (show ¬T \ S ⊆ B from
      fun hw => h (Subset.antisymm hbs hw))
    obtain ⟨xt,xs⟩ := mem_sdiff.mp ht
    let F (R : Finset α) : ℤ := if S ⊆ R ∧ Disjoint R B then (-1 : ℤ)^S.card else 0
    calc
      _ = ∑ R ∈ T.powerset, (-1 : ℤ)^R.card * F R := by
        refine sum_congr rfl fun R _ => ?_
        unfold bracket F
        split
        · next hR => exact diff_sign (card_le_card hR.1)
        · exact (mul_zero _).symm
      _ = 0 := power_cancel T x xt F (by
        intro R _
        have same : ∀ z, z ≠ x → (z ∈ toggle x R ↔ z ∈ R) := by
          intro z hz; by_cases h : x ∈ R <;> simp [toggle,h,hz]
        have h₁ : S ⊆ toggle x R ↔ S ⊆ R := by
          constructor <;> intro u z hz
          · exact (same z (by rintro rfl; contradiction)).mp (u hz)
          · exact (same z (by rintro rfl; contradiction)).mpr (u hz)
        have h₂ : Disjoint (toggle x R) B ↔ Disjoint R B := by
          simp only [disjoint_right]
          constructor <;> intro u z hz
          · exact mt (same z (by rintro rfl; contradiction)).mpr (u hz)
          · exact mt (same z (by rintro rfl; contradiction)).mp (u hz)
        unfold F
        simp only [h₁,h₂])
  · apply sum_eq_zero
    intro R _
    exact ite_eq_right fun ⟨hsr,d⟩ => hd (Disjoint.mono_left hsr d)

private def coverTerm (S B : Finset α) : ℤ :=
  if B ⊆ P.upper S then (-1 : ℤ)^B.card else 0

def shore (R B : Finset α) : ℤ :=
  ∑ S ∈ R.powerset, (-1 : ℤ)^(R.card-S.card) * P.coverTerm S B

private theorem shore_expand {T R : Finset α} (hr : R ⊆ T) (B : Finset α) :
    (if Disjoint R B then P.shore R B else 0) =
      ∑ S ∈ T.powerset, bracket R S B * P.coverTerm S B := by
  by_cases h : Disjoint R B
  · rw [ite_eq_left h, shore]
    calc
      _ = ∑ S ∈ R.powerset, bracket R S B * P.coverTerm S B := by
        refine sum_congr rfl fun S hS => ?_
        rw [bracket, ite_eq_left ⟨mem_powerset.mp hS,h⟩]
      _ = _ := by
        apply sum_subset (powerset_mono.mpr hr)
        intro S _ hS
        simp [bracket,mt mem_powerset.mpr hS]
  · simp [h,bracket]

theorem shore_indicator (T : Finset α) :
    (∑ R ∈ T.powerset, ∑ B ∈ T.powerset,
      if Disjoint R B then P.shore R B else 0) =
      if P.IsAntichain T then 1 else 0 := by
  rw [← P.cover_indicator]
  calc
    _ = ∑ R ∈ T.powerset, ∑ S ∈ T.powerset, ∑ B ∈ T.powerset,
        bracket R S B * P.coverTerm S B := by
      refine sum_congr rfl fun R hR => ?_
      rw [sum_comm (s := T.powerset) (t := T.powerset)
        (f := fun S B => bracket R S B * P.coverTerm S B)]
      exact sum_congr rfl fun B _ => P.shore_expand (mem_powerset.mp hR) B
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S hS => ?_
      rw [sum_comm]
      rw [sum_eq_single_of_mem (T \ S) (mem_powerset.mpr sdiff_subset)]
      · rw [← sum_mul, interval (mem_powerset.mp hS) sdiff_subset]
        simp [coverTerm]
      · intro B hB hn
        rw [← sum_mul, interval (mem_powerset.mp hS) (mem_powerset.mp hB),
          ite_eq_right hn, zero_mul]


/-- Inclusion and exclusion of unused points of the second set. -/
private theorem second (S B : Finset α) :
    P.coverTerm S B = ∑ D ∈ B.powerset,
      if Disjoint D (P.upper S) then (-1 : ℤ)^(B.card-D.card) else 0 := by
  by_cases h : B ⊆ P.upper S
  · rw [coverTerm, ite_eq_left h, sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro D hd hn
      apply ite_eq_right
      intro e
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
      exact disjoint_left.mp e hx (h (mem_powerset.mp hd hx))
  rw [coverTerm, ite_eq_right h]
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp h
  let F (D : Finset α) : ℤ := if Disjoint D (P.upper S) then (-1 : ℤ)^B.card else 0
  symm
  calc
    _ = ∑ D ∈ B.powerset, (-1 : ℤ)^D.card * F D := by
      refine sum_congr rfl fun D hD => ?_
      unfold F
      rw [diff_sign (card_le_card (mem_powerset.mp hD))]
      split <;> ring
    _ = 0 := power_cancel B x hx F (by
      intro D _
      have same : ∀ z, z ∈ P.upper S → (z ∈ toggle x D ↔ z ∈ D) := by
        intro z hz
        have he : z ≠ x := by rintro rfl; contradiction
        by_cases u : x ∈ D <;> simp [toggle,u,he]
      have h' : Disjoint (toggle x D) (P.upper S) ↔ Disjoint D (P.upper S) := by
        simp only [disjoint_right]
        constructor <;> intro a z hz
        · exact mt (same z hz).mpr (a hz)
        · exact mt (same z hz).mp (a hz)
      simp only [F,h'])

omit [DecidableEq α] in
private theorem flip_allowed (S D : Finset α) :
    Disjoint D (P.upper S) ↔ Disjoint S (P.reversed.upper D) := by
  simp only [disjoint_left]
  constructor
  · intro h a ha he
    obtain ⟨b,hb,hba⟩ := P.reversed.above.mp he
    exact h hb (P.above.mpr ⟨a,ha,hba⟩)
  · intro h b hb he
    obtain ⟨a,ha,hab⟩ := P.above.mp he
    exact h ha (P.reversed.above.mpr ⟨b,hb,hab⟩)

theorem shore_reverse (R B : Finset α) : P.shore R B = P.reversed.shore B R := by
  simp only [shore, second, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => sum_congr rfl fun S _ => ?_
  simp only [P.flip_allowed S D]
  split <;> ring

#print axioms shore_reverse

#print axioms cover_indicator
#print axioms shore_indicator
end P23.SPO
