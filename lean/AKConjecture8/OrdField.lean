/-!
# Ordered Field Abstraction and Finite-Dimensional Cauchy-Schwarz (Pure Init)

Zero external dependencies (no Mathlib). Provides a minimal `OrdField` typeclass
capturing the algebraic and order axioms of any ordered field (e.g., `Q` or `R`),
together with finite sums `finSum` over `Fin n` and the universal finite-dimensional
Cauchy-Schwarz inequality `cauchy_schwarz_fin`.
-/

namespace AKConjecture8

class OrdField (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  le : α → α → Prop
  lt : α → α → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b, lt a b ↔ (le a b ∧ ¬ le b a)
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

section FieldBasics
variable {α : Type} [F : OrdField α]

scoped notation "𝟎" => OrdField.zero
scoped notation "𝟏" => OrdField.one
scoped infixl:65 " ⊞ " => OrdField.add
scoped prefix:75 "⊖ " => OrdField.neg
scoped infixl:70 " ⊗ " => OrdField.mul
scoped prefix:80 "invF " => OrdField.inv
scoped infix:50 " ≼ " => OrdField.le
scoped infix:50 " ≺ " => OrdField.lt

def sub (a b : α) : α := a ⊞ (⊖ b)
scoped infixl:65 " ⊟ " => sub

def div (a b : α) : α := a ⊗ (invF b)
scoped infixl:70 " ⊘ " => div

def two : α := 𝟏 ⊞ 𝟏
def four : α := two ⊞ two

theorem add_zero (a : α) : a ⊞ 𝟎 = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : α) : a ⊞ (⊖ a) = 𝟎 := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : α) : a ⊗ 𝟏 = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : α) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : α} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖ a) ⊞ (a ⊞ b) = (⊖ a) ⊞ (a ⊞ c) := congrArg (F.add (⊖ a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : α) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : α) : 𝟎 ⊗ a = 𝟎 := by
  rw [F.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a ⊞ b = 𝟎) : b = ⊖ a := by
  have h1 : a ⊞ b = a ⊞ (⊖ a) := by rw [h, add_right_neg]
  exact add_left_cancel h1

theorem neg_neg (a : α) : ⊖ (⊖ a) = a := by
  symm; exact neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_zero : (⊖ 𝟎 : α) = 𝟎 := by
  symm; exact neg_eq_of_add_eq_zero (F.zero_add 𝟎)

theorem neg_add (a b : α) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b))
      = a ⊞ (b ⊞ ((⊖ a) ⊞ (⊖ b))) := F.add_assoc _ _ _
    _ = a ⊞ (((⊖ a) ⊞ (⊖ b)) ⊞ b) := by rw [F.add_comm b]
    _ = a ⊞ ((⊖ a) ⊞ ((⊖ b) ⊞ b)) := by rw [F.add_assoc]
    _ = a ⊞ ((⊖ a) ⊞ 𝟎) := by rw [F.add_left_neg]
    _ = a ⊞ (⊖ a) := by rw [add_zero]
    _ = 𝟎 := add_right_neg a

theorem mul_neg (a b : α) : a ⊗ (⊖ b) = ⊖ (a ⊗ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : α) : (⊖ a) ⊗ b = ⊖ (a ⊗ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : α) : (⊖ a) ⊗ (⊖ b) = a ⊗ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : α) : a ⊟ a = 𝟎 := add_right_neg a

theorem sub_add_cancel (a b : α) : (a ⊟ b) ⊞ b = a := by
  unfold sub
  rw [F.add_assoc, F.add_left_neg, add_zero]

theorem add_sub_cancel (a b : α) : (a ⊞ b) ⊟ b = a := by
  unfold sub
  rw [F.add_assoc, add_right_neg, add_zero]

theorem mul_sub (a b c : α) : a ⊗ (b ⊟ c) = (a ⊗ b) ⊟ (a ⊗ c) := by
  unfold sub; rw [F.left_distrib, mul_neg]

theorem sub_mul (a b c : α) : (a ⊟ b) ⊗ c = (a ⊗ c) ⊟ (b ⊗ c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem inv_mul_cancel (a : α) (ha : a ≠ 𝟎) : (invF a) ⊗ a = 𝟏 := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem le_of_lt {a b : α} (h : a ≺ b) : a ≼ b :=
  ((F.lt_iff_le_not_le a b).mp h).1

theorem ne_of_lt {a b : α} (h : a ≺ b) : a ≠ b := by
  intro heq
  have h2 := ((F.lt_iff_le_not_le a b).mp h).2
  rw [heq] at h2
  exact h2 (F.le_refl b)

theorem ne_zero_of_pos {a : α} (h : 𝟎 ≺ a) : a ≠ 𝟎 :=
  fun heq => ne_of_lt h heq.symm

theorem add_le_add_right {a b : α} (c : α) (h : a ≼ b) : a ⊞ c ≼ b ⊞ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : α} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  F.le_trans _ (b ⊞ c) _ (add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem add_nonneg {a b : α} (ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) : 𝟎 ≼ a ⊞ b := by
  have h := add_le_add ha hb
  rw [F.zero_add] at h
  exact h

theorem sub_nonneg_of_le {a b : α} (h : a ≼ b) : 𝟎 ≼ b ⊟ a := by
  have h1 := add_le_add_right (⊖ a) h
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : α} (h : 𝟎 ≼ b ⊟ a) : a ≼ b := by
  have h1 := add_le_add_right a h
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : α} (h : a ≼ 𝟎) : 𝟎 ≼ ⊖ a := by
  have h1 := sub_nonneg_of_le h
  unfold sub at h1
  rw [F.zero_add] at h1
  exact h1

theorem sq_nonneg (a : α) : 𝟎 ≼ a ⊗ a := by
  cases F.le_total 𝟎 a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn : 𝟎 ≼ ⊖ a := neg_nonneg_of_nonpos h
    have hsq := F.mul_nonneg (⊖ a) (⊖ a) hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≼ b) (hc : 𝟎 ≼ c) : c ⊗ a ≼ c ⊗ b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact F.mul_nonneg c (b ⊟ a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≼ b) (hc : 𝟎 ≼ c) : a ⊗ c ≼ b ⊗ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem inv_pos_of_pos {a : α} (ha : 𝟎 ≺ a) : 𝟎 ≺ (invF a) := by
  have hne : a ≠ 𝟎 := ne_zero_of_pos ha
  cases F.le_total 𝟎 (invF a) with
  | inl hle =>
    rw [F.lt_iff_le_not_le]
    refine ⟨hle, fun hge => ?_⟩
    have h0 : (invF a) ⊗ a ≼ 𝟎 := by
      have h1 := mul_le_mul_of_nonneg_right hge (le_of_lt ha)
      rw [zero_mul] at h1
      exact h1
    rw [inv_mul_cancel a hne] at h0
    exact ((F.lt_iff_le_not_le 𝟎 𝟏).mp F.zero_lt_one).2 h0
  | inr hle =>
    have h0 : (invF a) ⊗ a ≼ 𝟎 := by
      have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt ha)
      rw [zero_mul] at h1
      exact h1
    rw [inv_mul_cancel a hne] at h0
    exact absurd h0 ((F.lt_iff_le_not_le 𝟎 𝟏).mp F.zero_lt_one).2

theorem add_pos {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ a ⊞ b := by
  rw [F.lt_iff_le_not_le]
  refine ⟨add_nonneg (le_of_lt ha) (le_of_lt hb), fun hle => ?_⟩
  have h1 : a ≼ ⊖ b := by
    have h2 := add_le_add_right (⊖ b) hle
    rw [F.add_assoc, add_right_neg, add_zero, F.zero_add] at h2
    exact h2
  have h3 : 𝟎 ≼ ⊖ b := F.le_trans 𝟎 a (⊖ b) (le_of_lt ha) h1
  have h4 : b ≼ 𝟎 := by
    have h5 := add_le_add_right b h3
    rw [F.zero_add, F.add_left_neg] at h5
    exact h5
  exact ((F.lt_iff_le_not_le 𝟎 b).mp hb).2 h4

theorem two_pos : (𝟎 : α) ≺ two := add_pos F.zero_lt_one F.zero_lt_one

theorem div_nonneg {a b : α} (ha : 𝟎 ≼ a) (hb : 𝟎 ≺ b) : 𝟎 ≼ a ⊘ b :=
  F.mul_nonneg a (invF b) ha (le_of_lt (inv_pos_of_pos hb))

theorem div_mul_cancel {a b : α} (hb : b ≠ 𝟎) : (a ⊘ b) ⊗ b = a := by
  unfold div
  rw [F.mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel {a b : α} (hb : b ≠ 𝟎) : (a ⊗ b) ⊘ b = a := by
  unfold div
  rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem div_le_div_of_nonneg_right {a b c : α} (h : a ≼ b) (hc : 𝟎 ≺ c) : a ⊘ c ≼ b ⊘ c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos_of_pos hc))

theorem le_div_iff_mul_le {a b c : α} (hc : 𝟎 ≺ c) : a ≼ b ⊘ c ↔ a ⊗ c ≼ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_zero_of_pos hc)] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right h hc
    rw [mul_div_cancel (ne_zero_of_pos hc)] at h1
    exact h1

theorem div_le_iff_le_mul {a b c : α} (hc : 𝟎 ≺ c) : a ⊘ c ≼ b ↔ a ≼ b ⊗ c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_zero_of_pos hc)] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right h hc
    rw [mul_div_cancel (ne_zero_of_pos hc)] at h1
    exact h1

theorem inv_mul_rev (a b : α) (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) : (invF (a ⊗ b)) = (invF b) ⊗ (invF a) := by
  have hab : a ⊗ b ≠ 𝟎 := by
    intro h
    have h1 : (a ⊗ b) ⊗ ((invF b) ⊗ (invF a)) = 𝟎 := by rw [h, zero_mul]
    have h2 : (a ⊗ b) ⊗ ((invF b) ⊗ (invF a)) = 𝟏 := by
      rw [F.mul_assoc a b, ← F.mul_assoc b (invF b), F.mul_inv_cancel b hb, F.one_mul, F.mul_inv_cancel a ha]
    rw [h2] at h1
    exact ne_of_lt F.zero_lt_one h1.symm
  have hmul : (a ⊗ b) ⊗ ((invF b) ⊗ (invF a)) = (a ⊗ b) ⊗ (invF (a ⊗ b)) := by
    rw [F.mul_inv_cancel (a ⊗ b) hab, F.mul_assoc a b, ← F.mul_assoc b (invF b),
        F.mul_inv_cancel b hb, F.one_mul, F.mul_inv_cancel a ha]
  have h3 := congrArg (F.mul (invF (a ⊗ b))) hmul
  rw [← F.mul_assoc, inv_mul_cancel (a ⊗ b) hab, F.one_mul, ← F.mul_assoc, inv_mul_cancel (a ⊗ b) hab, F.one_mul] at h3
  exact h3.symm

/-! ### Finite Sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → α) → α
  | 0, _ => 𝟎
  | n + 1, f => finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => (𝟎 : α)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, add_zero]

theorem finSum_add (n : Nat) (f g : Fin n → α) :
    finSum n (fun i => f i ⊞ g i) = finSum n f ⊞ finSum n g := by
  induction n with
  | zero => simp only [finSum, F.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    calc (finSum n (fun i => f i.castSucc) ⊞ finSum n (fun i => g i.castSucc)) ⊞ (f (Fin.last n) ⊞ g (Fin.last n))
        = finSum n (fun i => f i.castSucc) ⊞ (finSum n (fun i => g i.castSucc) ⊞ (f (Fin.last n) ⊞ g (Fin.last n))) := F.add_assoc _ _ _
      _ = finSum n (fun i => f i.castSucc) ⊞ ((finSum n (fun i => g i.castSucc) ⊞ f (Fin.last n)) ⊞ g (Fin.last n)) := by rw [F.add_assoc]
      _ = finSum n (fun i => f i.castSucc) ⊞ ((f (Fin.last n) ⊞ finSum n (fun i => g i.castSucc)) ⊞ g (Fin.last n)) := by rw [F.add_comm (finSum n (fun i => g i.castSucc))]
      _ = finSum n (fun i => f i.castSucc) ⊞ (f (Fin.last n) ⊞ (finSum n (fun i => g i.castSucc) ⊞ g (Fin.last n))) := by rw [F.add_assoc]
      _ = (finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)) ⊞ (finSum n (fun i => g i.castSucc) ⊞ g (Fin.last n)) := (F.add_assoc _ _ _).symm

theorem finSum_sub (n : Nat) (f g : Fin n → α) :
    finSum n (fun i => f i ⊟ g i) = finSum n f ⊟ finSum n g := by
  have h := finSum_add n (fun i => f i ⊟ g i) g
  have hfg : (fun i => (f i ⊟ g i) ⊞ g i) = f := funext (fun i => sub_add_cancel (f i) (g i))
  rw [hfg] at h
  have h2 := congrArg (fun x => x ⊟ finSum n g) h
  rw [add_sub_cancel] at h2
  exact h2.symm

theorem finSum_mul_left (n : Nat) (c : α) (f : Fin n → α) :
    finSum n (fun i => c ⊗ f i) = c ⊗ finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← F.left_distrib]

theorem finSum_mul_right (n : Nat) (f : Fin n → α) (c : α) :
    finSum n (fun i => f i ⊗ c) = finSum n f ⊗ c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← right_distrib]

theorem finSum_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem finSum_le {n : Nat} {f g : Fin n → α} (h : ∀ i, f i ≼ g i) :
    finSum n f ≼ finSum n g := by
  induction n with
  | zero => exact F.le_refl 𝟎
  | succ n ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_nonneg {n : Nat} {f : Fin n → α} (h : ∀ i, 𝟎 ≼ f i) :
    𝟎 ≼ finSum n f := by
  have h1 := finSum_le h
  rw [finSum_zero] at h1
  exact h1

theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → α) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

/-! ### Universal Finite-Dimensional Cauchy-Schwarz Inequality -/

/-- Exact Lagrange / Cauchy-Schwarz algebraic identity in any ordered field:
    `(∑ f_i^2)(∑ g_i^2) - (∑ f_i g_i)^2 = (1/2) ∑_i ∑_j (f_i g_j - f_j g_i)^2 ≥ 0`. -/
theorem cauchy_schwarz_fin (n : Nat) (f g : Fin n → α) :
    (finSum n (fun i => f i ⊗ g i)) ⊗ (finSum n (fun i => f i ⊗ g i)) ≼
    (finSum n (fun i => f i ⊗ f i)) ⊗ (finSum n (fun i => g i ⊗ g i)) := by
  let D : α := finSum n (fun i => finSum n (fun j =>
    ((f i ⊗ g j) ⊟ (f j ⊗ g i)) ⊗ ((f i ⊗ g j) ⊟ (f j ⊗ g i))))
  have hD_nonneg : 𝟎 ≼ D := finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  -- Expand each square: (a - b)^2 = a^2 + b^2 - 2 a b
  have hsq : ∀ (a b : α), (a ⊟ b) ⊗ (a ⊟ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊟ ((a ⊗ b) ⊞ (a ⊗ b)) := by
    intro a b
    unfold sub
    rw [right_distrib, F.left_distrib, F.left_distrib, neg_mul, mul_neg, neg_mul_neg, neg_add]
    calc ((a ⊗ a) ⊞ (⊖ (a ⊗ b))) ⊞ ((⊖ (b ⊗ a)) ⊞ (b ⊗ b))
        = (a ⊗ a) ⊞ ((⊖ (a ⊗ b)) ⊞ ((⊖ (a ⊗ b)) ⊞ (b ⊗ b))) := by rw [F.mul_comm b a, F.add_assoc]
      _ = (a ⊗ a) ⊞ (((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b))) ⊞ (b ⊗ b)) := by rw [← F.add_assoc (⊖ (a ⊗ b))]
      _ = (a ⊗ a) ⊞ ((b ⊗ b) ⊞ ((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b)))) := by rw [F.add_comm ((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b)))]
      _ = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b))) := (F.add_assoc _ _ _).symm
  have hD_eq : D = two ⊗ (((finSum n (fun i => f i ⊗ f i)) ⊗ (finSum n (fun i => g i ⊗ g i))) ⊟
                          ((finSum n (fun i => f i ⊗ g i)) ⊗ (finSum n (fun i => f i ⊗ g i)))) := by
    -- Compute D termwise via double sums
    have h1 : D =
        (finSum n (fun i => finSum n (fun j => ((f i ⊗ g j) ⊗ (f i ⊗ g j)) ⊞ ((f j ⊗ g i) ⊗ (f j ⊗ g i))))) ⊟
        (finSum n (fun i => finSum n (fun j => ((f i ⊗ g j) ⊗ (f j ⊗ g i)) ⊞ ((f i ⊗ g j) ⊗ (f j ⊗ g i))))) := by
      dsimp only [D]
      have step1 : ∀ i, finSum n (fun j => ((f i ⊗ g j) ⊟ (f j ⊗ g i)) ⊗ ((f i ⊗ g j) ⊟ (f j ⊗ g i))) =
          finSum n (fun j => ((f i ⊗ g j) ⊗ (f i ⊗ g j)) ⊞ ((f j ⊗ g i) ⊗ (f j ⊗ g i))) ⊟
          finSum n (fun j => ((f i ⊗ g j) ⊗ (f j ⊗ g i)) ⊞ ((f i ⊗ g j) ⊗ (f j ⊗ g i))) := by
        intro i
        rw [← finSum_sub]
        exact finSum_congr (fun j => hsq (f i ⊗ g j) (f j ⊗ g i))
      rw [finSum_congr step1, finSum_sub]
    have hP1 : finSum n (fun i => finSum n (fun j => (f i ⊗ g j) ⊗ (f i ⊗ g j))) =
        (finSum n (fun i => f i ⊗ f i)) ⊗ (finSum n (fun j => g j ⊗ g j)) := by
      have ha : ∀ i j, (f i ⊗ g j) ⊗ (f i ⊗ g j) = (f i ⊗ f i) ⊗ (g j ⊗ g j) := by
        intro i j
        calc (f i ⊗ g j) ⊗ (f i ⊗ g j)
            = f i ⊗ (g j ⊗ (f i ⊗ g j)) := F.mul_assoc _ _ _
          _ = f i ⊗ ((g j ⊗ f i) ⊗ g j) := by rw [← F.mul_assoc (g j)]
          _ = f i ⊗ ((f i ⊗ g j) ⊗ g j) := by rw [F.mul_comm (g j) (f i)]
          _ = f i ⊗ (f i ⊗ (g j ⊗ g j)) := by rw [F.mul_assoc (f i)]
          _ = (f i ⊗ f i) ⊗ (g j ⊗ g j) := (F.mul_assoc _ _ _).symm
      rw [finSum_congr (fun i => finSum_congr (fun j => ha i j))]
      rw [finSum_congr (fun i => finSum_mul_left n (f i ⊗ f i) (fun j => g j ⊗ g j))]
      rw [finSum_mul_right]
    have hP2 : finSum n (fun i => finSum n (fun j => (f j ⊗ g i) ⊗ (f j ⊗ g i))) =
        (finSum n (fun i => f i ⊗ f i)) ⊗ (finSum n (fun j => g j ⊗ g j)) := by
      rw [finSum_comm]
      exact hP1
    have hCross : finSum n (fun i => finSum n (fun j => (f i ⊗ g j) ⊗ (f j ⊗ g i))) =
        (finSum n (fun i => f i ⊗ g i)) ⊗ (finSum n (fun j => f j ⊗ g j)) := by
      have hb : ∀ i j, (f i ⊗ g j) ⊗ (f j ⊗ g i) = (f i ⊗ g i) ⊗ (f j ⊗ g j) := by
        intro i j
        calc (f i ⊗ g j) ⊗ (f j ⊗ g i)
            = f i ⊗ (g j ⊗ (f j ⊗ g i)) := F.mul_assoc _ _ _
          _ = f i ⊗ ((f j ⊗ g i) ⊗ g j) := by rw [F.mul_comm (g j)]
          _ = f i ⊗ ((g i ⊗ f j) ⊗ g j) := by rw [F.mul_comm (f j) (g i)]
          _ = f i ⊗ (g i ⊗ (f j ⊗ g j)) := by rw [F.mul_assoc (g i)]
          _ = (f i ⊗ g i) ⊗ (f j ⊗ g j) := (F.mul_assoc _ _ _).symm
      rw [finSum_congr (fun i => finSum_congr (fun j => hb i j))]
      rw [finSum_congr (fun i => finSum_mul_left n (f i ⊗ g i) (fun j => f j ⊗ g j))]
      rw [finSum_mul_right]
    rw [h1]
    rw [finSum_congr (fun i => finSum_add n _ _), finSum_add, hP1, hP2]
    rw [finSum_congr (fun i => finSum_add n _ _), finSum_add, hCross]
    unfold two
    rw [right_distrib, F.one_mul]
    -- (A + A) - (B + B) = (A - B) + (A - B)
    let A := (finSum n (fun i => f i ⊗ f i)) ⊗ (finSum n (fun j => g j ⊗ g j))
    let B := (finSum n (fun i => f i ⊗ g i)) ⊗ (finSum n (fun j => f j ⊗ g j))
    show (A ⊞ A) ⊟ (B ⊞ B) = (A ⊟ B) ⊞ (A ⊟ B)
    unfold sub
    rw [neg_add]
    calc (A ⊞ A) ⊞ ((⊖ B) ⊞ (⊖ B))
        = A ⊞ (A ⊞ ((⊖ B) ⊞ (⊖ B))) := F.add_assoc _ _ _
      _ = A ⊞ (((⊖ B) ⊞ (⊖ B)) ⊞ A) := by rw [F.add_comm A ((⊖ B) ⊞ (⊖ B))]
      _ = A ⊞ ((⊖ B) ⊞ ((⊖ B) ⊞ A)) := by rw [F.add_assoc]
      _ = A ⊞ ((⊖ B) ⊞ (A ⊞ (⊖ B))) := by rw [F.add_comm (⊖ B) A]
      _ = (A ⊞ (⊖ B)) ⊞ (A ⊞ (⊖ B)) := (F.add_assoc _ _ _).symm
  rw [hD_eq] at hD_nonneg
  have htwo_pos : (𝟎 : α) ≺ two := two_pos
  have hdiff_nonneg : 𝟎 ≼ ((finSum n (fun i => f i ⊗ f i)) ⊗ (finSum n (fun i => g i ⊗ g i))) ⊟
                           ((finSum n (fun i => f i ⊗ g i)) ⊗ (finSum n (fun i => f i ⊗ g i))) := by
    have hinv := inv_pos_of_pos htwo_pos
    have hmul := mul_le_mul_of_nonneg_left hD_nonneg (le_of_lt hinv)
    rw [mul_zero, ← F.mul_assoc, inv_mul_cancel two (ne_zero_of_pos htwo_pos), F.one_mul] at hmul
    exact hmul
  exact le_of_sub_nonneg hdiff_nonneg

/-- Double-index Cauchy-Schwarz over `Fin m × Fin n`. -/
theorem cauchy_schwarz_fin2 (m n : Nat) (f g : Fin m → Fin n → α) :
    (finSum m (fun i => finSum n (fun j => f i j ⊗ g i j))) ⊗
    (finSum m (fun i => finSum n (fun j => f i j ⊗ g i j))) ≼
    (finSum m (fun i => finSum n (fun j => f i j ⊗ f i j))) ⊗
    (finSum m (fun i => finSum n (fun j => g i j ⊗ g i j))) := by
  let D : α := finSum m (fun i1 => finSum n (fun j1 =>
    finSum m (fun i2 => finSum n (fun j2 =>
      ((f i1 j1 ⊗ g i2 j2) ⊟ (f i2 j2 ⊗ g i1 j1)) ⊗ ((f i1 j1 ⊗ g i2 j2) ⊟ (f i2 j2 ⊗ g i1 j1))))))
  have hD_nonneg : 𝟎 ≼ D :=
    finSum_nonneg (fun _ => finSum_nonneg (fun _ => finSum_nonneg (fun _ => finSum_nonneg (fun _ => sq_nonneg _))))
  have hsq : ∀ (a b : α), (a ⊟ b) ⊗ (a ⊟ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊟ ((a ⊗ b) ⊞ (a ⊗ b)) := by
    intro a b
    unfold sub
    rw [right_distrib, F.left_distrib, F.left_distrib, neg_mul, mul_neg, neg_mul_neg, neg_add]
    calc ((a ⊗ a) ⊞ (⊖ (a ⊗ b))) ⊞ ((⊖ (b ⊗ a)) ⊞ (b ⊗ b))
        = (a ⊗ a) ⊞ ((⊖ (a ⊗ b)) ⊞ ((⊖ (a ⊗ b)) ⊞ (b ⊗ b))) := by rw [F.mul_comm b a, F.add_assoc]
      _ = (a ⊗ a) ⊞ (((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b))) ⊞ (b ⊗ b)) := by rw [← F.add_assoc (⊖ (a ⊗ b))]
      _ = (a ⊗ a) ⊞ ((b ⊗ b) ⊞ ((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b)))) := by rw [F.add_comm ((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b)))]
      _ = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((⊖ (a ⊗ b)) ⊞ (⊖ (a ⊗ b))) := (F.add_assoc _ _ _).symm
  let Sff := finSum m (fun i => finSum n (fun j => f i j ⊗ f i j))
  let Sgg := finSum m (fun i => finSum n (fun j => g i j ⊗ g i j))
  let Sfg := finSum m (fun i => finSum n (fun j => f i j ⊗ g i j))
  have hP1 : finSum m (fun i1 => finSum n (fun j1 =>
      finSum m (fun i2 => finSum n (fun j2 => (f i1 j1 ⊗ g i2 j2) ⊗ (f i1 j1 ⊗ g i2 j2))))) = Sff ⊗ Sgg := by
    have ha : ∀ i1 j1 i2 j2, (f i1 j1 ⊗ g i2 j2) ⊗ (f i1 j1 ⊗ g i2 j2) =
        (f i1 j1 ⊗ f i1 j1) ⊗ (g i2 j2 ⊗ g i2 j2) := by
      intro i1 j1 i2 j2
      calc (f i1 j1 ⊗ g i2 j2) ⊗ (f i1 j1 ⊗ g i2 j2)
          = f i1 j1 ⊗ (g i2 j2 ⊗ (f i1 j1 ⊗ g i2 j2)) := F.mul_assoc _ _ _
        _ = f i1 j1 ⊗ ((g i2 j2 ⊗ f i1 j1) ⊗ g i2 j2) := by rw [← F.mul_assoc (g i2 j2)]
        _ = f i1 j1 ⊗ ((f i1 j1 ⊗ g i2 j2) ⊗ g i2 j2) := by rw [F.mul_comm (g i2 j2) (f i1 j1)]
        _ = f i1 j1 ⊗ (f i1 j1 ⊗ (g i2 j2 ⊗ g i2 j2)) := by rw [F.mul_assoc (f i1 j1)]
        _ = (f i1 j1 ⊗ f i1 j1) ⊗ (g i2 j2 ⊗ g i2 j2) := (F.mul_assoc _ _ _).symm
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (fun j2 => ha i1 j1 i2 j2))))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_mul_left n (f i1 j1 ⊗ f i1 j1) _)))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_mul_left m (f i1 j1 ⊗ f i1 j1) _))]
    rw [finSum_congr (fun i1 => finSum_mul_right n _ Sgg)]
    rw [finSum_mul_right m _ Sgg]
  have hP2 : finSum m (fun i1 => finSum n (fun j1 =>
      finSum m (fun i2 => finSum n (fun j2 => (f i2 j2 ⊗ g i1 j1) ⊗ (f i2 j2 ⊗ g i1 j1))))) = Sff ⊗ Sgg := by
    have hsw1 : ∀ i1, finSum n (fun j1 => finSum m (fun i2 => finSum n (fun j2 => (f i2 j2 ⊗ g i1 j1) ⊗ (f i2 j2 ⊗ g i1 j1)))) =
        finSum m (fun i2 => finSum n (fun j2 => finSum n (fun j1 => (f i2 j2 ⊗ g i1 j1) ⊗ (f i2 j2 ⊗ g i1 j1)))) := by
      intro i1
      rw [finSum_comm n m]
      exact finSum_congr (fun i2 => finSum_comm n n _)
    rw [finSum_congr hsw1, finSum_comm m m]
    rw [finSum_congr (fun i2 => finSum_comm m n _)]
    exact hP1
  have hCross : finSum m (fun i1 => finSum n (fun j1 =>
      finSum m (fun i2 => finSum n (fun j2 => (f i1 j1 ⊗ g i2 j2) ⊗ (f i2 j2 ⊗ g i1 j1))))) = Sfg ⊗ Sfg := by
    have hb : ∀ i1 j1 i2 j2, (f i1 j1 ⊗ g i2 j2) ⊗ (f i2 j2 ⊗ g i1 j1) =
        (f i1 j1 ⊗ g i1 j1) ⊗ (f i2 j2 ⊗ g i2 j2) := by
      intro i1 j1 i2 j2
      calc (f i1 j1 ⊗ g i2 j2) ⊗ (f i2 j2 ⊗ g i1 j1)
          = f i1 j1 ⊗ (g i2 j2 ⊗ (f i2 j2 ⊗ g i1 j1)) := F.mul_assoc _ _ _
        _ = f i1 j1 ⊗ ((f i2 j2 ⊗ g i1 j1) ⊗ g i2 j2) := by rw [F.mul_comm (g i2 j2)]
        _ = f i1 j1 ⊗ ((g i1 j1 ⊗ f i2 j2) ⊗ g i2 j2) := by rw [F.mul_comm (f i2 j2) (g i1 j1)]
        _ = f i1 j1 ⊗ (g i1 j1 ⊗ (f i2 j2 ⊗ g i2 j2)) := by rw [F.mul_assoc (g i1 j1)]
        _ = (f i1 j1 ⊗ g i1 j1) ⊗ (f i2 j2 ⊗ g i2 j2) := (F.mul_assoc _ _ _).symm
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (fun j2 => hb i1 j1 i2 j2))))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_mul_left n (f i1 j1 ⊗ g i1 j1) _)))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_mul_left m (f i1 j1 ⊗ g i1 j1) _))]
    rw [finSum_congr (fun i1 => finSum_mul_right n _ Sfg)]
    rw [finSum_mul_right m _ Sfg]
  have hD_eq : D = two ⊗ ((Sff ⊗ Sgg) ⊟ (Sfg ⊗ Sfg)) := by
    dsimp only [D]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (fun j2 => hsq _ _))))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_sub n _ _)))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_sub m _ _))]
    rw [finSum_congr (fun i1 => finSum_sub n _ _), finSum_sub m _ _]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_add n _ _)))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_add m _ _))]
    rw [finSum_congr (fun i1 => finSum_add n _ _), finSum_add m _ _, hP1, hP2]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_add n _ _)))]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_add m _ _))]
    rw [finSum_congr (fun i1 => finSum_add n _ _), finSum_add m _ _, hCross]
    unfold two
    rw [right_distrib, F.one_mul]
    let A := Sff ⊗ Sgg
    let B := Sfg ⊗ Sfg
    show (A ⊞ A) ⊟ (B ⊞ B) = (A ⊟ B) ⊞ (A ⊟ B)
    unfold sub
    rw [neg_add]
    calc (A ⊞ A) ⊞ ((⊖ B) ⊞ (⊖ B))
        = A ⊞ (A ⊞ ((⊖ B) ⊞ (⊖ B))) := F.add_assoc _ _ _
      _ = A ⊞ (((⊖ B) ⊞ (⊖ B)) ⊞ A) := by rw [F.add_comm A ((⊖ B) ⊞ (⊖ B))]
      _ = A ⊞ ((⊖ B) ⊞ ((⊖ B) ⊞ A)) := by rw [F.add_assoc]
      _ = A ⊞ ((⊖ B) ⊞ (A ⊞ (⊖ B))) := by rw [F.add_comm (⊖ B) A]
      _ = (A ⊞ (⊖ B)) ⊞ (A ⊞ (⊖ B)) := (F.add_assoc _ _ _).symm
  rw [hD_eq] at hD_nonneg
  have htwo_pos : (𝟎 : α) ≺ two := two_pos
  have hinv := inv_pos_of_pos htwo_pos
  have hmul := mul_le_mul_of_nonneg_left hD_nonneg (le_of_lt hinv)
  rw [mul_zero, ← F.mul_assoc, inv_mul_cancel two (ne_zero_of_pos htwo_pos), F.one_mul] at hmul
  exact le_of_sub_nonneg hmul

end FieldBasics
end AKConjecture8
