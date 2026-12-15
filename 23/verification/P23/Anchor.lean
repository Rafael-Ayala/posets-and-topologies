import P23.Defs

/-! Triangle criterion and change of anchor. A matrix with isolated point
    o records the order on the complement, extended by the isolated o. -/
namespace P23.Anchor
variable {α : Type*}

def tri (s : α → α → ℤ) (a b c : α) := s a b + s b c + s c a

def bounded (s : α → α → ℤ) : Prop := ∀ a b, -1 ≤ s a b ∧ s a b ≤ 1
def skew (s : α → α → ℤ) : Prop := ∀ a b, s a b = -s b a
def valid (s : α → α → ℤ) : Prop := ∀ a b c, -1 ≤ tri s a b c ∧ tri s a b c ≤ 1
def composable (s : α → α → ℤ) : Prop :=
  ∀ a b c, s a b = 1 → s b c = 1 → s a c = 1

theorem criterion {s : α → α → ℤ} (h : skew s) (hb : bounded s) :
    valid s ↔ composable s := by
  constructor
  · intro H a b c ha hc
    have ht := (H a b c).2
    unfold tri at ht
    have := h c a
    have := (hb a c).2
    omega
  · intro H a b c
    have e1 := h a b
    have e2 := h b c
    have e3 := h c a
    have b1 := hb a b
    have b2 := hb b c
    have b3 := hb c a
    have f1 := H a b c
    have f2 := H b c a
    have f3 := H c a b
    have f4 := H c b a
    have f5 := H a c b
    have f6 := H b a c
    unfold tri
    omega

def sign (P : SPO α) (a b : α) : ℤ :=
  if P.lt a b then 1 else if P.lt b a then -1 else 0

theorem sign_skew (P : SPO α) : skew (sign P) := by
  intro a b
  cases e : P.lt a b with
  | true => simp [sign, e, P.asymm e]
  | false => cases e' : P.lt b a <;> simp [sign,e,e']

theorem sign_bounded (P : SPO α) : bounded (sign P) := by
  intro a b
  unfold sign
  split_ifs <;> decide

theorem sign_one (P : SPO α) (a b : α) : sign P a b = 1 ↔ P.lt a b = true := by
  unfold sign
  split_ifs <;> simp_all

theorem sign_valid (P : SPO α) : valid (sign P) := by
  rw [criterion (sign_skew P) (sign_bounded P)]
  intro a b c u v
  exact (sign_one P a c).mpr (P.trans a b c ((sign_one P a b).mp u) ((sign_one P b c).mp v))

def ofSign (s : α → α → ℤ) (h : skew s) (hb : bounded s) (v : valid s) : SPO α where
  lt a b := decide (s a b = 1)
  irrefl a := by simpa using (show s a a ≠ 1 by have := h a a; omega)
  trans a b c := by
    simp only [decide_eq_true_eq]
    exact (criterion h hb).mp v a b c

theorem sign_ofSign (s : α → α → ℤ) (h : skew s) (hb : bounded s) (v : valid s) :
    sign (ofSign s h hb v) = s := by
  funext a b
  have := h a b
  have ha := hb a b
  simp only [sign, ofSign, decide_eq_true_eq]
  split_ifs <;> omega

structure At (o : α) where
  s : α → α → ℤ
  anti : skew s
  bound : bounded s
  triangles : valid s
  iso : ∀ x, s o x = 0

theorem keep_tri {s : α → α → ℤ} (hs : skew s) (q a b c : α) :
    tri (tri s q) a b c = tri s a b c := by
  simp only [tri]
  have ha := hs a q
  have hb := hs b q
  have hc := hs c q
  omega

variable {o : α}
def change (q : α) (t : At o) : At q where
  s := tri t.s q
  anti a b := by
    have := t.anti a b
    have ha := t.anti q a
    have hb := t.anti q b
    simp only [tri]; omega
  bound := t.triangles q
  triangles a b c := by rw [keep_tri t.anti]; exact t.triangles a b c
  iso x := by
    have := t.anti q q
    have hx := t.anti q x
    simp only [tri]; omega

theorem undo (q : α) (t : At o) : change o (change q t) = t := by
  have h : tri (tri t.s q) o = t.s := by
    funext a b
    rw [keep_tri t.anti]
    simp only [tri,t.iso, t.anti b o]; ring
  cases t
  unfold change
  simp_all

def move (o q : α) : At o ≃ At q :=
  ⟨change q, change o, undo q, undo o⟩

#print axioms criterion
#print axioms sign_valid
#print axioms sign_ofSign
#print axioms keep_tri
#print axioms move
end P23.Anchor
