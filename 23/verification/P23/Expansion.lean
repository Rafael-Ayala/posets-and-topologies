import P23.Center

/-!
Precise targets for the two-level expansion. The definitions ending in
"Statement" are propositions, with no proofs assumed. The lemmas below
are independently proved, and do not depend on those propositions.
-/
namespace P23
namespace SPO
variable {α : Type} [Fintype α] [DecidableEq α] (P : SPO α)

def reversed : SPO α where
  lt x y := P.lt y x
  irrefl := P.irrefl
  trans _ _ _ x y := P.trans _ _ _ y x

def ac (m : ℕ) := (Finset.univ.powersetCard m).filter P.IsAntichain

def upTerm (r b : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 r, ∑ M ∈ P.ac j,
    (((P.reversed.upper M).card.choose (r-j) : ℕ) : ℤ) *
    ∑ S ∈ M.powerset.erase ∅, (-1 : ℤ)^(r-S.card+b) * ((P.upper S).card.choose b : ℤ)

def expanded (m : ℕ) : ℤ :=
  let n := Fintype.card α
  (n.choose m : ℤ) +
    ∑ r ∈ Finset.Icc 1 (m/2), ∑ b ∈ Finset.Icc r (m-r),
      (((n-r-b).choose (m-r-b) : ℕ) : ℤ) *
        (P.upTerm r b + if r < b then P.reversed.upTerm r b else 0)

def expansionStatement : Prop :=
  ∀ m, m ≤ Fintype.card α → ((P.ac m).card : ℤ) = P.expanded m

/-- The individual binomial moment of upper neighborhoods of triples. -/
def tripleMoment (b : ℕ) : ℕ := ∑ T ∈ P.ac 3, (P.upper T).card.choose b

/-- Two orders of an unordered pair and three choices for its complement. -/
def refinedStatement : Prop :=
  ∀ b, 6 * P.tripleMoment b =
    2 * ∑ S ∈ P.ac 2, ∑ z ∈ P.central S,
      ((P.upper S).card + (P.inside S z).card).choose b

theorem mem_central_iff {S : Finset α} (hS : P.IsAntichain S) (z : α) :
    z ∈ P.central S ↔ z ∉ S ∧ P.IsAntichain (insert z S) := by
  simp only [central, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with haz | ha'
    · subst a
      rcases Finset.mem_insert.mp hb with hbz | hb'
      · subst b
        exact P.irrefl _
      · exact (h b hb').2
    · rcases Finset.mem_insert.mp hb with hbz | hb'
      · subst b
        exact (h a ha').1
      · exact hS a ha' b hb'
  · rintro ⟨hz,h⟩
    refine ⟨hz, fun x hx => ?_⟩
    exact ⟨h x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_self ..),
      h z (Finset.mem_insert_self ..) x (Finset.mem_insert_of_mem hx)⟩

omit [DecidableEq α] in
theorem mem_ac {S : Finset α} {m : ℕ} :
    S ∈ P.ac m ↔ S.card = m ∧ P.IsAntichain S := by
  simp [ac]

/-- Count a marked antichain with a distinguished member in either order. -/
theorem distinguished (r : ℕ) (w : Finset α → ℕ) :
    (r+1) * ∑ T ∈ P.ac (r+1), w T =
    ∑ S ∈ P.ac r, ∑ z ∈ P.central S, w (insert z S) := by
  calc
    _ = ∑ T ∈ P.ac (r+1), ∑ _z ∈ T, w T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      simp [(P.mem_ac.mp hT).1]
    _ = ∑ p ∈ (P.ac (r+1)).sigma (fun T => T), w p.1 := by
      rw [Finset.sum_sigma]
    _ = ∑ p ∈ (P.ac r).sigma P.central, w (insert p.2 p.1) := by
      symm
      refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩)
        (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S,z⟩ hp
        obtain ⟨hS,hz⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hcard,hac⟩ := P.mem_ac.mp hS
        obtain ⟨hn,hi⟩ := (P.mem_central_iff hac z).mp hz
        rw [Finset.mem_sigma]
        exact ⟨P.mem_ac.mpr
          ⟨(Finset.card_insert_of_notMem hn).trans (congrArg Nat.succ hcard),hi⟩,
          Finset.mem_insert_self ..⟩
      · rintro ⟨T,z⟩ hp
        obtain ⟨hT,hz⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hcard,hac⟩ := P.mem_ac.mp hT
        have he : P.IsAntichain (T.erase z) := fun a ha b hb =>
          hac a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        rw [Finset.mem_sigma]
        refine ⟨P.mem_ac.mpr ⟨?_,he⟩,
          (P.mem_central_iff he z).mpr ⟨Finset.notMem_erase _ _,?_⟩⟩
        · have hz' : z ∈ T := hz
          have hc : T.card = r+1 := hcard
          rw [Finset.card_erase_of_mem hz', hc, Nat.add_sub_cancel]
        · simpa only [Finset.insert_erase (show z ∈ T from hz)] using hac
      · rintro ⟨S,z⟩ hp
        have hz : z ∉ S := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
        simp [hz]
      · rintro ⟨T,z⟩ hp
        have hz : z ∈ T := (Finset.mem_sigma.mp hp).2
        simp [Finset.insert_erase hz]
      · intro p _
        rfl
    _ = _ := by rw [Finset.sum_sigma]

theorem refined : P.refinedStatement := by
  intro b
  have h := P.distinguished 2 (fun T => (P.upper T).card.choose b)
  change 3 * P.tripleMoment b = _ at h
  calc
    _ = 2 * (3 * P.tripleMoment b) := by omega
    _ = _ := by rw [h]; simp_rw [P.center_moment]
#print axioms distinguished
#print axioms refined
end SPO
end P23
