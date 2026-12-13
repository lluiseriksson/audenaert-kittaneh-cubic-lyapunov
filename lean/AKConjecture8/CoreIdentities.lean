import AKConjecture8.OrdField

/-!
# Core Algebraic Identities for Audenaert-Kittaneh Conjecture 8 (Pure Init)

Proves the fundamental ordered-field identities and inequalities underpinning
Theorems 1.2 through 1.6 of the manuscript:
1. `cubic_factorization` and `cubic_ge_linear`:
   `T^3 / (2 S^2) - T / 2 = (T - S) + (T - S)^2 (T + 2 S) / (2 S^2) >= T - S`.
2. `harmonic_weighted_sq_le`, `harmonic_parseval_scalar`, and `harmonic_block_lyapunov_scalar`:
   `(x + y)^2 / (a + b) <= x^2 / a + y^2 / b`,
   `2 a b / (a + b) * (x + y)^2 <= 2 a x^2 + 2 b y^2`, and
   `2 * (u + v)^2 / (a + b) <= 2 u^2 / a + 2 v^2 / b`.
3. `commuting_f_mono` and `commuting_f_subadd`:
   Exact ordered-field monotonicity and subadditivity of
   `f_c(x) = x + c - sqrt(x^2 + c^2)` (giving `c'_comm = 1` for all `n >= 2`).
4. `commuting_eq51_scalar`:
   Exact `c_comm = 1/2` scalar inequality for arbitrary `n` commuting terms.
-/

namespace AKConjecture8

section CoreIdentities
variable {α : Type} [F : OrdField α]

/-! ### Helper order lemmas -/

theorem le_antisymm {a b : α} (h1 : a ≼ b) (h2 : b ≼ a) : a = b := by
  by_cases h : a = b
  · exact h
  · exfalso
    have hx1 : (𝟎 : α) ≼ b ⊟ a := sub_nonneg_of_le h1
    have hx2 : b ⊟ a ≼ (𝟎 : α) := by
      have ht := add_le_add_right (⊖ a) h2
      rw [add_right_neg] at ht
      exact ht
    have hne : b ⊟ a ≠ (𝟎 : α) := by
      intro hz
      have ht : (b ⊟ a) ⊞ a = (𝟎 : α) ⊞ a := congrArg (fun t => t ⊞ a) hz
      rw [sub_add_cancel, F.zero_add] at ht
      exact h ht.symm
    rcases F.le_total (𝟎 : α) (invF (b ⊟ a)) with hi | hi
    · have hm := mul_le_mul_of_nonneg_right hx2 hi
      rw [zero_mul, F.mul_inv_cancel (b ⊟ a) hne] at hm
      exact (F.lt_iff_le_not_le 𝟎 𝟏).mp F.zero_lt_one |>.2 hm
    · have hni : (𝟎 : α) ≼ ⊖ (invF (b ⊟ a)) := neg_nonneg_of_nonpos hi
      have hm := mul_le_mul_of_nonneg_right hx1 hni
      rw [zero_mul, mul_neg, F.mul_inv_cancel (b ⊟ a) hne] at hm
      have h3 := F.add_le_add_left (𝟎 : α) (⊖ (𝟏 : α)) (𝟏 : α) hm
      rw [add_zero, add_right_neg] at h3
      exact (F.lt_iff_le_not_le 𝟎 𝟏).mp F.zero_lt_one |>.2 h3

theorem le_of_sq_le_sq {a b : α} (_ha : (𝟎 : α) ≼ a) (hb : (𝟎 : α) ≼ b)
    (hsq : a ⊗ a ≼ b ⊗ b) : a ≼ b := by
  rcases F.le_total a b with h | h
  · exact h
  · by_cases heq : a = b
    · rw [heq]; exact F.le_refl b
    · exfalso
      have hba : (𝟎 : α) ≼ a ⊟ b := sub_nonneg_of_le h
      have hba_ne : a ⊟ b ≠ (𝟎 : α) := by
        intro hz
        have h1 : (a ⊟ b) ⊞ b = (𝟎 : α) ⊞ b := congrArg (fun t => t ⊞ b) hz
        rw [sub_add_cancel, F.zero_add] at h1
        exact heq h1
      have hba_pos : (𝟎 : α) ≺ a ⊟ b := by
        rw [F.lt_iff_le_not_le]
        exact ⟨hba, fun hle => hba_ne (le_antisymm hle hba)⟩
      have hab_pos : (𝟎 : α) ≺ a ⊞ b := by
        have hle1 : a ⊟ b ≼ a ⊞ b := by
          have h1 : (𝟎 : α) ≼ b ⊞ b := add_nonneg hb hb
          have h2 := F.add_le_add_left (𝟎 : α) (b ⊞ b) (a ⊟ b) h1
          rw [add_zero] at h2
          have h3 : (a ⊟ b) ⊞ (b ⊞ b) = a ⊞ b := by
            rw [← F.add_assoc, sub_add_cancel]
          rw [h3] at h2
          exact h2
        rw [F.lt_iff_le_not_le]
        refine ⟨F.le_trans _ _ _ (le_of_lt hba_pos) hle1, fun hle => ?_⟩
        exact (F.lt_iff_le_not_le 𝟎 (a ⊟ b)).mp hba_pos |>.2 (F.le_trans _ _ _ hle1 hle)
      have hprod_pos : (𝟎 : α) ≺ (a ⊟ b) ⊗ (a ⊞ b) := F.mul_pos _ _ hba_pos hab_pos
      have hdiff_eq : (a ⊟ b) ⊗ (a ⊞ b) = (a ⊗ a) ⊟ (b ⊗ b) := by
        rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm b a]
        unfold sub
        rw [neg_add, ← F.add_assoc, F.add_assoc (a ⊗ a) (a ⊗ b) (⊖ (a ⊗ b)),
            add_right_neg, add_zero]
      rw [hdiff_eq] at hprod_pos
      have hnonpos : (a ⊗ a) ⊟ (b ⊗ b) ≼ (𝟎 : α) := by
        have h1 := add_le_add_right (⊖ (b ⊗ b)) hsq
        rw [add_right_neg] at h1
        exact h1
      exact (F.lt_iff_le_not_le _ _).mp hprod_pos |>.2 hnonpos

/-! ### Theorem 1.2 Algebraic Core: Exact Cubic-Lyapunov Factorization -/

/-- Exact polynomial identity in any ordered field:
    `T^3 - T S^2 = 2 S^2 (T - S) + (T - S)^2 (T + 2 S)`. -/
theorem cubic_factorization (T S : α) :
    (T ⊗ T ⊗ T) ⊟ (T ⊗ (S ⊗ S)) =
      (two ⊗ (S ⊗ S) ⊗ (T ⊟ S)) ⊞ (((T ⊟ S) ⊗ (T ⊟ S)) ⊗ (T ⊞ (two ⊗ S))) := by
  have hInner :
      (two ⊗ (S ⊗ S)) ⊞ ((T ⊟ S) ⊗ (T ⊞ (two ⊗ S))) = T ⊗ (T ⊞ S) := by
    rw [sub_mul, F.left_distrib T T (two ⊗ S), F.left_distrib S T (two ⊗ S)]
    have h1 : S ⊗ (two ⊗ S) = two ⊗ (S ⊗ S) := by
      rw [← F.mul_assoc, F.mul_comm S two, F.mul_assoc]
    have h2 : T ⊗ (two ⊗ S) = (T ⊗ S) ⊞ (T ⊗ S) := by
      unfold two
      rw [right_distrib, F.one_mul, F.left_distrib]
    have h3 : S ⊗ T = T ⊗ S := F.mul_comm S T
    rw [h1, h2, h3]
    unfold sub
    rw [neg_add]
    let A := two ⊗ (S ⊗ S)
    let B := T ⊗ T
    let C := T ⊗ S
    show A ⊞ ((B ⊞ (C ⊞ C)) ⊞ ((⊖ C) ⊞ (⊖ A))) = T ⊗ (T ⊞ S)
    calc A ⊞ ((B ⊞ (C ⊞ C)) ⊞ ((⊖ C) ⊞ (⊖ A)))
        = A ⊞ (((B ⊞ (C ⊞ C)) ⊞ (⊖ C)) ⊞ (⊖ A)) := by rw [← F.add_assoc (B ⊞ (C ⊞ C))]
      _ = A ⊞ ((⊖ A) ⊞ ((B ⊞ (C ⊞ C)) ⊞ (⊖ C))) := by rw [F.add_comm _ (⊖ A)]
      _ = (A ⊞ (⊖ A)) ⊞ ((B ⊞ (C ⊞ C)) ⊞ (⊖ C)) := (F.add_assoc _ _ _).symm
      _ = (B ⊞ (C ⊞ C)) ⊞ (⊖ C) := by rw [add_right_neg, F.zero_add]
      _ = B ⊞ ((C ⊞ C) ⊞ (⊖ C)) := F.add_assoc _ _ _
      _ = B ⊞ (C ⊞ (C ⊞ (⊖ C))) := by rw [F.add_assoc C C (⊖ C)]
      _ = B ⊞ C := by rw [add_right_neg, add_zero]
      _ = T ⊗ (T ⊞ S) := (F.left_distrib T T S).symm
  have hRHS :
      (two ⊗ (S ⊗ S) ⊗ (T ⊟ S)) ⊞ (((T ⊟ S) ⊗ (T ⊟ S)) ⊗ (T ⊞ (two ⊗ S))) =
      (T ⊟ S) ⊗ ((two ⊗ (S ⊗ S)) ⊞ ((T ⊟ S) ⊗ (T ⊞ (two ⊗ S)))) := by
    rw [F.left_distrib (T ⊟ S), F.mul_comm (T ⊟ S) (two ⊗ (S ⊗ S)), F.mul_assoc (T ⊟ S) (T ⊟ S)]
  rw [hRHS, hInner]
  calc (T ⊗ T ⊗ T) ⊟ (T ⊗ (S ⊗ S))
      = T ⊗ ((T ⊗ T) ⊟ (S ⊗ S)) := by rw [mul_sub, F.mul_assoc]
    _ = T ⊗ ((T ⊟ S) ⊗ (T ⊞ S)) := by
        congr 1
        rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm S T]
        unfold sub
        rw [neg_add, ← F.add_assoc, F.add_assoc (T ⊗ T) (T ⊗ S) (⊖ (T ⊗ S)),
            add_right_neg, add_zero]
    _ = (T ⊟ S) ⊗ (T ⊗ (T ⊞ S)) := by
        rw [← F.mul_assoc, F.mul_comm T (T ⊟ S), F.mul_assoc]

/-- Master cubic-over-linear domination in any ordered field:
    for all `0 <= T` and `0 < S`,
    `T - S <= T^3 / (2 S^2) - T / 2`. -/
theorem cubic_ge_linear {T S : α} (hT : (𝟎 : α) ≼ T) (hS : (𝟎 : α) ≺ S) :
    T ⊟ S ≼ ((T ⊗ T ⊗ T) ⊘ (two ⊗ (S ⊗ S))) ⊟ (T ⊘ two) := by
  have hS2_pos : (𝟎 : α) ≺ S ⊗ S := F.mul_pos S S hS hS
  have h2_pos : (𝟎 : α) ≺ two := two_pos
  have h2S2_pos : (𝟎 : α) ≺ two ⊗ (S ⊗ S) := F.mul_pos two (S ⊗ S) h2_pos hS2_pos
  have h2_ne : (two : α) ≠ (𝟎 : α) := ne_zero_of_pos h2_pos
  have hS2_ne : S ⊗ S ≠ (𝟎 : α) := ne_zero_of_pos hS2_pos
  have hRHS :
      ((T ⊗ T ⊗ T) ⊘ (two ⊗ (S ⊗ S))) ⊟ (T ⊘ two) =
      ((T ⊗ T ⊗ T) ⊟ (T ⊗ (S ⊗ S))) ⊘ (two ⊗ (S ⊗ S)) := by
    have hT2 : T ⊘ two = (T ⊗ (S ⊗ S)) ⊘ (two ⊗ (S ⊗ S)) := by
      unfold div
      rw [inv_mul_rev two (S ⊗ S) h2_ne hS2_ne]
      calc T ⊗ (invF two)
          = T ⊗ ((𝟏 : α) ⊗ (invF two)) := by rw [F.one_mul]
        _ = T ⊗ (((S ⊗ S) ⊗ (invF (S ⊗ S))) ⊗ (invF two)) := by
            rw [F.mul_inv_cancel (S ⊗ S) hS2_ne]
        _ = T ⊗ ((S ⊗ S) ⊗ ((invF (S ⊗ S)) ⊗ (invF two))) := by
            rw [F.mul_assoc (S ⊗ S)]
        _ = (T ⊗ (S ⊗ S)) ⊗ ((invF (S ⊗ S)) ⊗ (invF two)) :=
            (F.mul_assoc T (S ⊗ S) _).symm
    rw [hT2]
    unfold div
    rw [sub_mul]
  rw [hRHS, le_div_iff_mul_le h2S2_pos, F.mul_comm (T ⊟ S) (two ⊗ (S ⊗ S)),
      cubic_factorization T S]
  have hsq : (𝟎 : α) ≼ (T ⊟ S) ⊗ (T ⊟ S) := sq_nonneg (T ⊟ S)
  have h2S : (𝟎 : α) ≼ two ⊗ S := F.mul_nonneg two S (le_of_lt h2_pos) (le_of_lt hS)
  have hT2S : (𝟎 : α) ≼ T ⊞ (two ⊗ S) := add_nonneg hT h2S
  have hrem : (𝟎 : α) ≼ ((T ⊟ S) ⊗ (T ⊟ S)) ⊗ (T ⊞ (two ⊗ S)) := F.mul_nonneg _ _ hsq hT2S
  have hle := F.add_le_add_left (𝟎 : α) (((T ⊟ S) ⊗ (T ⊟ S)) ⊗ (T ⊞ (two ⊗ S)))
                (two ⊗ (S ⊗ S) ⊗ (T ⊟ S)) hrem
  rw [add_zero] at hle
  exact hle

/-! ### Harmonic-Mean Cauchy-Schwarz Identity (Used in Theorems 1.3 and 1.4) -/

/-- Exact scalar identity:
    `(a + b) (b u^2 + a v^2) - a b (u + v)^2 = (b u - a v)^2`. -/
theorem harmonic_weighted_identity (a b u v : α) :
    ((a ⊞ b) ⊗ ((b ⊗ (u ⊗ u)) ⊞ (a ⊗ (v ⊗ v)))) ⊟ ((a ⊗ b) ⊗ ((u ⊞ v) ⊗ (u ⊞ v))) =
      ((b ⊗ u) ⊟ (a ⊗ v)) ⊗ ((b ⊗ u) ⊟ (a ⊗ v)) := by
  have h1 : (a ⊞ b) ⊗ ((b ⊗ (u ⊗ u)) ⊞ (a ⊗ (v ⊗ v))) =
      (((a ⊗ b) ⊗ (u ⊗ u)) ⊞ ((a ⊗ b) ⊗ (v ⊗ v))) ⊞
      (((b ⊗ u) ⊗ (b ⊗ u)) ⊞ ((a ⊗ v) ⊗ (a ⊗ v))) := by
    rw [right_distrib, F.left_distrib, F.left_distrib]
    have t1 : a ⊗ (b ⊗ (u ⊗ u)) = (a ⊗ b) ⊗ (u ⊗ u) := (F.mul_assoc a b (u ⊗ u)).symm
    have t2 : a ⊗ (a ⊗ (v ⊗ v)) = (a ⊗ v) ⊗ (a ⊗ v) := by
      calc a ⊗ (a ⊗ (v ⊗ v)) = (a ⊗ a) ⊗ (v ⊗ v) := (F.mul_assoc a a (v ⊗ v)).symm
        _ = ((a ⊗ a) ⊗ v) ⊗ v := (F.mul_assoc (a ⊗ a) v v).symm
        _ = (a ⊗ (a ⊗ v)) ⊗ v := by rw [F.mul_assoc a a v]
        _ = (a ⊗ (v ⊗ a)) ⊗ v := by rw [F.mul_comm a v]
        _ = ((a ⊗ v) ⊗ a) ⊗ v := by rw [← F.mul_assoc a v a]
        _ = (a ⊗ v) ⊗ (a ⊗ v) := F.mul_assoc (a ⊗ v) a v
    have t3 : b ⊗ (b ⊗ (u ⊗ u)) = (b ⊗ u) ⊗ (b ⊗ u) := by
      calc b ⊗ (b ⊗ (u ⊗ u)) = (b ⊗ b) ⊗ (u ⊗ u) := (F.mul_assoc b b (u ⊗ u)).symm
        _ = ((b ⊗ b) ⊗ u) ⊗ u := (F.mul_assoc (b ⊗ b) u u).symm
        _ = (b ⊗ (b ⊗ u)) ⊗ u := by rw [F.mul_assoc b b u]
        _ = (b ⊗ (u ⊗ b)) ⊗ u := by rw [F.mul_comm b u]
        _ = ((b ⊗ u) ⊗ b) ⊗ u := by rw [← F.mul_assoc b u b]
        _ = (b ⊗ u) ⊗ (b ⊗ u) := F.mul_assoc (b ⊗ u) b u
    have t4 : b ⊗ (a ⊗ (v ⊗ v)) = (a ⊗ b) ⊗ (v ⊗ v) := by
      rw [← F.mul_assoc, F.mul_comm b a]
    rw [t1, t2, t3, t4]
    let p1 := (a ⊗ b) ⊗ (u ⊗ u)
    let p2 := (a ⊗ v) ⊗ (a ⊗ v)
    let p3 := (b ⊗ u) ⊗ (b ⊗ u)
    let p4 := (a ⊗ b) ⊗ (v ⊗ v)
    show (p1 ⊞ p2) ⊞ (p3 ⊞ p4) = (p1 ⊞ p4) ⊞ (p3 ⊞ p2)
    calc (p1 ⊞ p2) ⊞ (p3 ⊞ p4)
        = (p1 ⊞ p2) ⊞ (p4 ⊞ p3) := by rw [F.add_comm p3 p4]
      _ = p1 ⊞ (p2 ⊞ (p4 ⊞ p3)) := F.add_assoc _ _ _
      _ = p1 ⊞ ((p4 ⊞ p3) ⊞ p2) := by rw [F.add_comm p2 (p4 ⊞ p3)]
      _ = p1 ⊞ (p4 ⊞ (p3 ⊞ p2)) := by rw [F.add_assoc p4 p3 p2]
      _ = (p1 ⊞ p4) ⊞ (p3 ⊞ p2) := (F.add_assoc _ _ _).symm
  have h2 : (a ⊗ b) ⊗ ((u ⊞ v) ⊗ (u ⊞ v)) =
      (((a ⊗ b) ⊗ (u ⊗ u)) ⊞ ((a ⊗ b) ⊗ (v ⊗ v))) ⊞
      (((b ⊗ u) ⊗ (a ⊗ v)) ⊞ ((b ⊗ u) ⊗ (a ⊗ v))) := by
    have huv : (u ⊞ v) ⊗ (u ⊞ v) = ((u ⊗ u) ⊞ (v ⊗ v)) ⊞ ((u ⊗ v) ⊞ (u ⊗ v)) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm v u]
      let q1 := u ⊗ u; let q2 := u ⊗ v; let q3 := v ⊗ v
      show (q1 ⊞ q2) ⊞ (q2 ⊞ q3) = (q1 ⊞ q3) ⊞ (q2 ⊞ q2)
      calc (q1 ⊞ q2) ⊞ (q2 ⊞ q3)
          = q1 ⊞ (q2 ⊞ (q2 ⊞ q3)) := F.add_assoc _ _ _
        _ = q1 ⊞ ((q2 ⊞ q2) ⊞ q3) := by rw [F.add_assoc q2 q2 q3]
        _ = q1 ⊞ (q3 ⊞ (q2 ⊞ q2)) := by rw [F.add_comm (q2 ⊞ q2) q3]
        _ = (q1 ⊞ q3) ⊞ (q2 ⊞ q2) := (F.add_assoc _ _ _).symm
    have hcross : (a ⊗ b) ⊗ (u ⊗ v) = (b ⊗ u) ⊗ (a ⊗ v) := by
      calc (a ⊗ b) ⊗ (u ⊗ v) = ((a ⊗ b) ⊗ u) ⊗ v := (F.mul_assoc (a ⊗ b) u v).symm
        _ = ((b ⊗ a) ⊗ u) ⊗ v := by rw [F.mul_comm a b]
        _ = (b ⊗ (a ⊗ u)) ⊗ v := by rw [F.mul_assoc b a u]
        _ = (b ⊗ (u ⊗ a)) ⊗ v := by rw [F.mul_comm a u]
        _ = ((b ⊗ u) ⊗ a) ⊗ v := by rw [← F.mul_assoc b u a]
        _ = (b ⊗ u) ⊗ (a ⊗ v) := F.mul_assoc (b ⊗ u) a v
    rw [huv, F.left_distrib, F.left_distrib, F.left_distrib, hcross]
  have h3 : ((b ⊗ u) ⊟ (a ⊗ v)) ⊗ ((b ⊗ u) ⊟ (a ⊗ v)) =
      (((b ⊗ u) ⊗ (b ⊗ u)) ⊞ ((a ⊗ v) ⊗ (a ⊗ v))) ⊟
      (((b ⊗ u) ⊗ (a ⊗ v)) ⊞ ((b ⊗ u) ⊗ (a ⊗ v))) := by
    rw [sub_mul, mul_sub, mul_sub, F.mul_comm (a ⊗ v) (b ⊗ u)]
    let x := (b ⊗ u) ⊗ (b ⊗ u)
    let y := (b ⊗ u) ⊗ (a ⊗ v)
    let z := (a ⊗ v) ⊗ (a ⊗ v)
    show (x ⊟ y) ⊟ (y ⊟ z) = (x ⊞ z) ⊟ (y ⊞ y)
    unfold sub
    rw [neg_add, neg_add, neg_neg]
    calc (x ⊞ (⊖ y)) ⊞ ((⊖ y) ⊞ z)
        = ((x ⊞ (⊖ y)) ⊞ (⊖ y)) ⊞ z := (F.add_assoc _ _ _).symm
      _ = (x ⊞ ((⊖ y) ⊞ (⊖ y))) ⊞ z := by rw [F.add_assoc x (⊖ y) (⊖ y)]
      _ = x ⊞ (((⊖ y) ⊞ (⊖ y)) ⊞ z) := F.add_assoc _ _ _
      _ = x ⊞ (z ⊞ ((⊖ y) ⊞ (⊖ y))) := by rw [F.add_comm _ z]
      _ = (x ⊞ z) ⊞ ((⊖ y) ⊞ (⊖ y)) := (F.add_assoc _ _ _).symm
  rw [h1, h2, h3]
  let M := ((a ⊗ b) ⊗ (u ⊗ u)) ⊞ ((a ⊗ b) ⊗ (v ⊗ v))
  let P := ((b ⊗ u) ⊗ (b ⊗ u)) ⊞ ((a ⊗ v) ⊗ (a ⊗ v))
  let Q := ((b ⊗ u) ⊗ (a ⊗ v)) ⊞ ((b ⊗ u) ⊗ (a ⊗ v))
  show (M ⊞ P) ⊟ (M ⊞ Q) = P ⊟ Q
  unfold sub
  rw [neg_add]
  calc (M ⊞ P) ⊞ ((⊖ M) ⊞ (⊖ Q))
      = ((M ⊞ P) ⊞ (⊖ M)) ⊞ (⊖ Q) := (F.add_assoc _ _ _).symm
    _ = ((P ⊞ M) ⊞ (⊖ M)) ⊞ (⊖ Q) := by rw [F.add_comm M P]
    _ = (P ⊞ (M ⊞ (⊖ M))) ⊞ (⊖ Q) := by rw [F.add_assoc P M (⊖ M)]
    _ = P ⊞ (⊖ Q) := by rw [add_right_neg, add_zero]

/-- Harmonic-weighted Cauchy-Schwarz inequality:
    for `a > 0`, `b > 0`, and any `u, v`:
    `(u + v)^2 / (a + b) <= u^2 / a + v^2 / b`. -/
theorem harmonic_weighted_sq_le {a b : α} (ha : (𝟎 : α) ≺ a) (hb : (𝟎 : α) ≺ b) (u v : α) :
    ((u ⊞ v) ⊗ (u ⊞ v)) ⊘ (a ⊞ b) ≼ ((u ⊗ u) ⊘ a) ⊞ ((v ⊗ v) ⊘ b) := by
  have hab_pos : (𝟎 : α) ≺ a ⊞ b := add_pos ha hb
  have hp_pos : (𝟎 : α) ≺ a ⊗ b := F.mul_pos a b ha hb
  have ha_ne : a ≠ (𝟎 : α) := ne_zero_of_pos ha
  have hb_ne : b ≠ (𝟎 : α) := ne_zero_of_pos hb
  have hle_raw : (a ⊗ b) ⊗ ((u ⊞ v) ⊗ (u ⊞ v)) ≼ (a ⊞ b) ⊗ ((b ⊗ (u ⊗ u)) ⊞ (a ⊗ (v ⊗ v))) := by
    apply le_of_sub_nonneg
    rw [harmonic_weighted_identity a b u v]
    exact sq_nonneg _
  rw [div_le_iff_le_mul hab_pos]
  have hrhs_eq :
      (a ⊗ b) ⊗ ((((u ⊗ u) ⊘ a) ⊞ ((v ⊗ v) ⊘ b)) ⊗ (a ⊞ b)) =
      (a ⊞ b) ⊗ ((b ⊗ (u ⊗ u)) ⊞ (a ⊗ (v ⊗ v))) := by
    rw [F.mul_comm (((u ⊗ u) ⊘ a) ⊞ ((v ⊗ v) ⊘ b)) (a ⊞ b), ← F.mul_assoc,
        F.mul_comm (a ⊗ b) (a ⊞ b), F.mul_assoc]
    congr 1
    rw [F.left_distrib]
    have t1 : (a ⊗ b) ⊗ ((u ⊗ u) ⊘ a) = b ⊗ (u ⊗ u) := by
      unfold div
      calc (a ⊗ b) ⊗ ((u ⊗ u) ⊗ (invF a))
          = (b ⊗ a) ⊗ ((invF a) ⊗ (u ⊗ u)) := by rw [F.mul_comm a b, F.mul_comm (u ⊗ u)]
        _ = ((b ⊗ a) ⊗ (invF a)) ⊗ (u ⊗ u) := (F.mul_assoc _ _ _).symm
        _ = (b ⊗ (a ⊗ (invF a))) ⊗ (u ⊗ u) := by rw [F.mul_assoc b a (invF a)]
        _ = b ⊗ (u ⊗ u) := by rw [F.mul_inv_cancel a ha_ne, mul_one]
    have t2 : (a ⊗ b) ⊗ ((v ⊗ v) ⊘ b) = a ⊗ (v ⊗ v) := by
      unfold div
      calc (a ⊗ b) ⊗ ((v ⊗ v) ⊗ (invF b))
          = (a ⊗ b) ⊗ ((invF b) ⊗ (v ⊗ v)) := by rw [F.mul_comm (v ⊗ v)]
        _ = ((a ⊗ b) ⊗ (invF b)) ⊗ (v ⊗ v) := (F.mul_assoc _ _ _).symm
        _ = (a ⊗ (b ⊗ (invF b))) ⊗ (v ⊗ v) := by rw [F.mul_assoc a b (invF b)]
        _ = a ⊗ (v ⊗ v) := by rw [F.mul_inv_cancel b hb_ne, mul_one]
    rw [t1, t2]
  have hinv := inv_pos_of_pos hp_pos
  have hmul := mul_le_mul_of_nonneg_left hle_raw (le_of_lt hinv)
  rw [← hrhs_eq, ← F.mul_assoc, inv_mul_cancel (a ⊗ b) (ne_zero_of_pos hp_pos), F.one_mul,
      ← F.mul_assoc, inv_mul_cancel (a ⊗ b) (ne_zero_of_pos hp_pos), F.one_mul] at hmul
  exact hmul

/-- Binary Parseval scalar inequality (Theorem 1.3 / Lemma 4.1):
    for `a > 0`, `b > 0`, and any `x, y`:
    `(2 a b / (a + b)) * (x + y)^2 <= 2 a x^2 + 2 b y^2`. -/
theorem harmonic_parseval_scalar {a b : α} (ha : (𝟎 : α) ≺ a) (hb : (𝟎 : α) ≺ b) (x y : α) :
    ((two ⊗ (a ⊗ b)) ⊘ (a ⊞ b)) ⊗ ((x ⊞ y) ⊗ (x ⊞ y)) ≼
      (two ⊗ (a ⊗ (x ⊗ x))) ⊞ (two ⊗ (b ⊗ (y ⊗ y))) := by
  have h := harmonic_weighted_sq_le hb ha x y
  rw [F.add_comm b a] at h
  have h2ab_pos : (𝟎 : α) ≺ two ⊗ (a ⊗ b) := F.mul_pos two (a ⊗ b) two_pos (F.mul_pos a b ha hb)
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt h2ab_pos)
  have ha_ne : a ≠ (𝟎 : α) := ne_zero_of_pos ha
  have hb_ne : b ≠ (𝟎 : α) := ne_zero_of_pos hb
  have hlhs : (two ⊗ (a ⊗ b)) ⊗ (((x ⊞ y) ⊗ (x ⊞ y)) ⊘ (a ⊞ b)) =
      ((two ⊗ (a ⊗ b)) ⊘ (a ⊞ b)) ⊗ ((x ⊞ y) ⊗ (x ⊞ y)) := by
    unfold div
    rw [← F.mul_assoc, F.mul_assoc (two ⊗ (a ⊗ b)) ((x ⊞ y) ⊗ (x ⊞ y)) (invF (a ⊞ b)),
        F.mul_comm ((x ⊞ y) ⊗ (x ⊞ y)) (invF (a ⊞ b)), ← F.mul_assoc]
  have hrhs : (two ⊗ (a ⊗ b)) ⊗ (((x ⊗ x) ⊘ b) ⊞ ((y ⊗ y) ⊘ a)) =
      (two ⊗ (a ⊗ (x ⊗ x))) ⊞ (two ⊗ (b ⊗ (y ⊗ y))) := by
    rw [F.left_distrib]
    have t1 : (two ⊗ (a ⊗ b)) ⊗ ((x ⊗ x) ⊘ b) = two ⊗ (a ⊗ (x ⊗ x)) := by
      unfold div
      calc (two ⊗ (a ⊗ b)) ⊗ ((x ⊗ x) ⊗ (invF b))
          = two ⊗ ((a ⊗ b) ⊗ ((invF b) ⊗ (x ⊗ x))) := by
            rw [F.mul_assoc, F.mul_comm (x ⊗ x)]
        _ = two ⊗ (((a ⊗ b) ⊗ (invF b)) ⊗ (x ⊗ x)) := by rw [← F.mul_assoc (a ⊗ b)]
        _ = two ⊗ ((a ⊗ (b ⊗ (invF b))) ⊗ (x ⊗ x)) := by rw [F.mul_assoc a b (invF b)]
        _ = two ⊗ (a ⊗ (x ⊗ x)) := by rw [F.mul_inv_cancel b hb_ne, mul_one]
    have t2 : (two ⊗ (a ⊗ b)) ⊗ ((y ⊗ y) ⊘ a) = two ⊗ (b ⊗ (y ⊗ y)) := by
      unfold div
      calc (two ⊗ (a ⊗ b)) ⊗ ((y ⊗ y) ⊗ (invF a))
          = two ⊗ ((b ⊗ a) ⊗ ((invF a) ⊗ (y ⊗ y))) := by
            rw [F.mul_assoc, F.mul_comm a b, F.mul_comm (y ⊗ y)]
        _ = two ⊗ (((b ⊗ a) ⊗ (invF a)) ⊗ (y ⊗ y)) := by rw [← F.mul_assoc (b ⊗ a)]
        _ = two ⊗ ((b ⊗ (a ⊗ (invF a))) ⊗ (y ⊗ y)) := by rw [F.mul_assoc b a (invF a)]
        _ = two ⊗ (b ⊗ (y ⊗ y)) := by rw [F.mul_inv_cancel a ha_ne, mul_one]
    rw [t1, t2]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Binary Block-Lyapunov scalar inequality (Theorem 1.4):
    for `a > 0`, `b > 0`, and any `u, v`:
    `2 * (u + v)^2 / (a + b) <= 2 * (u^2 / a) + 2 * (v^2 / b)`. -/
theorem harmonic_block_lyapunov_scalar {a b : α} (ha : (𝟎 : α) ≺ a) (hb : (𝟎 : α) ≺ b) (u v : α) :
    two ⊗ (((u ⊞ v) ⊗ (u ⊞ v)) ⊘ (a ⊞ b)) ≼
      (two ⊗ ((u ⊗ u) ⊘ a)) ⊞ (two ⊗ ((v ⊗ v) ⊘ b)) := by
  have h := mul_le_mul_of_nonneg_left (harmonic_weighted_sq_le ha hb u v) (le_of_lt two_pos)
  rw [F.left_distrib two ((u ⊗ u) ⊘ a) ((v ⊗ v) ⊘ b)] at h
  exact h

/-! ### Theorem 1.6 Algebraic Core: Classical Commuting Constants (`c_comm = 1/2`, `c'_comm = 1`) -/

/-- Monotonicity of `f_c(x) = x + c - sqrt(x^2 + c^2)` in any ordered field:
    if `0 <= r <= u`, `sr >= 0`, `su >= 0`, `sr^2 = r^2 + c^2`, `su^2 = u^2 + c^2`,
    then `(r + c) - sr <= (u + c) - su`. -/
theorem commuting_f_mono {r u c sr su : α}
    (hr : (𝟎 : α) ≼ r) (hu : (𝟎 : α) ≼ u) (hru : r ≼ u)
    (hsr : (𝟎 : α) ≼ sr) (hsu : (𝟎 : α) ≼ su)
    (hsr_sq : sr ⊗ sr = (r ⊗ r) ⊞ (c ⊗ c))
    (hsu_sq : su ⊗ su = (u ⊗ u) ⊞ (c ⊗ c)) :
    (r ⊞ c) ⊟ sr ≼ (u ⊞ c) ⊟ su := by
  have hr_le_sr : r ≼ sr := by
    apply le_of_sq_le_sq hr hsr
    rw [hsr_sq]
    have h1 := F.add_le_add_left (𝟎 : α) (c ⊗ c) (r ⊗ r) (sq_nonneg c)
    rw [add_zero] at h1; exact h1
  have hu_le_su : u ≼ su := by
    apply le_of_sq_le_sq hu hsu
    rw [hsu_sq]
    have h1 := F.add_le_add_left (𝟎 : α) (c ⊗ c) (u ⊗ u) (sq_nonneg c)
    rw [add_zero] at h1; exact h1
  have hstep : su ⊟ sr ≼ u ⊟ r := by
    by_cases hsum0 : su ⊞ sr = (𝟎 : α)
    · have hsr0 : sr = (𝟎 : α) := by
        apply le_antisymm _ hsr
        have h1 := F.add_le_add_left (𝟎 : α) su sr hsu
        rw [add_zero, F.add_comm sr su, hsum0] at h1
        exact h1
      have hsu0 : su = (𝟎 : α) := by
        rw [hsr0, add_zero] at hsum0; exact hsum0
      rw [hsu0, hsr0, sub_self]
      exact sub_nonneg_of_le hru
    · have hsum_nonneg : (𝟎 : α) ≼ su ⊞ sr := add_nonneg hsu hsr
      have hsum_pos : (𝟎 : α) ≺ su ⊞ sr := by
        rw [F.lt_iff_le_not_le]
        exact ⟨hsum_nonneg, fun hle => hsum0 (le_antisymm hle hsum_nonneg)⟩
      have hdiff_sq : (su ⊟ sr) ⊗ (su ⊞ sr) = (u ⊟ r) ⊗ (u ⊞ r) := by
        have hdiff : ∀ x y : α, (x ⊟ y) ⊗ (x ⊞ y) = (x ⊗ x) ⊟ (y ⊗ y) := fun x y => by
          rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm y x]
          unfold sub
          rw [neg_add, ← F.add_assoc, F.add_assoc (x ⊗ x) (x ⊗ y) (⊖ (x ⊗ y)),
              add_right_neg, add_zero]
        rw [hdiff su sr, hdiff u r, hsu_sq, hsr_sq]
        unfold sub
        rw [neg_add]
        let A := u ⊗ u; let B := r ⊗ r; let C := c ⊗ c
        show (A ⊞ C) ⊞ ((⊖ B) ⊞ (⊖ C)) = A ⊞ (⊖ B)
        calc (A ⊞ C) ⊞ ((⊖ B) ⊞ (⊖ C))
            = (A ⊞ C) ⊞ ((⊖ C) ⊞ (⊖ B)) := by rw [F.add_comm (⊖ B) (⊖ C)]
          _ = ((A ⊞ C) ⊞ (⊖ C)) ⊞ (⊖ B) := (F.add_assoc _ _ _).symm
          _ = (A ⊞ (C ⊞ (⊖ C))) ⊞ (⊖ B) := by rw [F.add_assoc A C (⊖ C)]
          _ = A ⊞ (⊖ B) := by rw [add_right_neg, add_zero]
      have hprod_le : (su ⊟ sr) ⊗ (su ⊞ sr) ≼ (u ⊟ r) ⊗ (su ⊞ sr) := by
        rw [hdiff_sq]
        exact mul_le_mul_of_nonneg_left (add_le_add hu_le_su hr_le_sr) (sub_nonneg_of_le hru)
      have hinv := inv_pos_of_pos hsum_pos
      have hm := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hinv)
      rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel (su ⊞ sr) hsum0, mul_one, mul_one] at hm
      exact hm
  have h1 := sub_nonneg_of_le hstep
  apply le_of_sub_nonneg
  have heq : ((u ⊞ c) ⊟ su) ⊟ ((r ⊞ c) ⊟ sr) = (u ⊟ r) ⊟ (su ⊟ sr) := by
    unfold sub
    rw [neg_add, neg_add, neg_add, neg_neg]
    calc ((u ⊞ c) ⊞ (⊖ su)) ⊞ (((⊖ r) ⊞ (⊖ c)) ⊞ sr)
        = (u ⊞ (c ⊞ (⊖ su))) ⊞ ((⊖ r) ⊞ ((⊖ c) ⊞ sr)) := by
          rw [F.add_assoc u c (⊖ su), F.add_assoc (⊖ r) (⊖ c) sr]
      _ = ((u ⊞ (c ⊞ (⊖ su))) ⊞ (⊖ r)) ⊞ ((⊖ c) ⊞ sr) := (F.add_assoc _ _ _).symm
      _ = ((u ⊞ (⊖ r)) ⊞ (c ⊞ (⊖ su))) ⊞ ((⊖ c) ⊞ sr) := by
          rw [F.add_assoc u (c ⊞ (⊖ su)) (⊖ r), F.add_comm (c ⊞ (⊖ su)) (⊖ r),
              ← F.add_assoc u (⊖ r) (c ⊞ (⊖ su))]
      _ = (u ⊞ (⊖ r)) ⊞ ((c ⊞ (⊖ su)) ⊞ ((⊖ c) ⊞ sr)) := F.add_assoc _ _ _
      _ = (u ⊞ (⊖ r)) ⊞ (((⊖ su) ⊞ c) ⊞ ((⊖ c) ⊞ sr)) := by rw [F.add_comm c (⊖ su)]
      _ = (u ⊞ (⊖ r)) ⊞ ((⊖ su) ⊞ ((c ⊞ (⊖ c)) ⊞ sr)) := by
          rw [F.add_assoc (⊖ su) c ((⊖ c) ⊞ sr), ← F.add_assoc c (⊖ c) sr]
      _ = (u ⊞ (⊖ r)) ⊞ ((⊖ su) ⊞ sr) := by rw [add_right_neg, F.zero_add]
  rw [heq]
  exact h1

/-- Exact algebraic subadditivity of `f_c(x) = x + c - sqrt(x^2 + c^2)` in any ordered field:
    for `x, y, c >= 0` with `sx^2 = x^2 + c^2`, `sy^2 = y^2 + c^2`, `sxy^2 = (x + y)^2 + c^2`,
    `((x + y) + c) - sxy <= (x + c - sx) + (y + c - sy)`. -/
theorem commuting_f_subadd {x y c sx sy sxy : α}
    (hx : (𝟎 : α) ≼ x) (hy : (𝟎 : α) ≼ y) (hc : (𝟎 : α) ≼ c)
    (hsx : (𝟎 : α) ≼ sx) (hsy : (𝟎 : α) ≼ sy) (hsxy : (𝟎 : α) ≼ sxy)
    (hsx_sq : sx ⊗ sx = (x ⊗ x) ⊞ (c ⊗ c))
    (hsy_sq : sy ⊗ sy = (y ⊗ y) ⊞ (c ⊗ c))
    (hsxy_sq : sxy ⊗ sxy = ((x ⊞ y) ⊗ (x ⊞ y)) ⊞ (c ⊗ c)) :
    ((x ⊞ y) ⊞ c) ⊟ sxy ≼ ((x ⊞ c) ⊟ sx) ⊞ ((y ⊞ c) ⊟ sy) := by
  have h1 : sx ⊗ sy ≼ (x ⊗ y) ⊞ (c ⊗ sxy) := by
    apply le_of_sq_le_sq (F.mul_nonneg sx sy hsx hsy)
      (add_nonneg (F.mul_nonneg x y hx hy) (F.mul_nonneg c sxy hc hsxy))
    have hlhs : (sx ⊗ sy) ⊗ (sx ⊗ sy) = ((x ⊗ x) ⊞ (c ⊗ c)) ⊗ ((y ⊗ y) ⊞ (c ⊗ c)) := by
      rw [← hsx_sq, ← hsy_sq]
      calc (sx ⊗ sy) ⊗ (sx ⊗ sy) = ((sx ⊗ sy) ⊗ sx) ⊗ sy := (F.mul_assoc _ _ _).symm
        _ = (sx ⊗ (sy ⊗ sx)) ⊗ sy := by rw [F.mul_assoc sx sy sx]
        _ = (sx ⊗ (sx ⊗ sy)) ⊗ sy := by rw [F.mul_comm sy sx]
        _ = ((sx ⊗ sx) ⊗ sy) ⊗ sy := by rw [← F.mul_assoc sx sx sy]
        _ = (sx ⊗ sx) ⊗ (sy ⊗ sy) := F.mul_assoc _ _ _
    have hxy_sq : (x ⊗ y) ⊗ (x ⊗ y) = (x ⊗ x) ⊗ (y ⊗ y) := by
      calc (x ⊗ y) ⊗ (x ⊗ y) = ((x ⊗ y) ⊗ x) ⊗ y := (F.mul_assoc _ _ _).symm
        _ = (x ⊗ (y ⊗ x)) ⊗ y := by rw [F.mul_assoc x y x]
        _ = (x ⊗ (x ⊗ y)) ⊗ y := by rw [F.mul_comm y x]
        _ = ((x ⊗ x) ⊗ y) ⊗ y := by rw [← F.mul_assoc x x y]
        _ = (x ⊗ x) ⊗ (y ⊗ y) := F.mul_assoc _ _ _
    have hcs_sq : (c ⊗ sxy) ⊗ (c ⊗ sxy) = (c ⊗ c) ⊗ (((x ⊞ y) ⊗ (x ⊞ y)) ⊞ (c ⊗ c)) := by
      rw [← hsxy_sq]
      calc (c ⊗ sxy) ⊗ (c ⊗ sxy) = ((c ⊗ sxy) ⊗ c) ⊗ sxy := (F.mul_assoc _ _ _).symm
        _ = (c ⊗ (sxy ⊗ c)) ⊗ sxy := by rw [F.mul_assoc c sxy c]
        _ = (c ⊗ (c ⊗ sxy)) ⊗ sxy := by rw [F.mul_comm sxy c]
        _ = ((c ⊗ c) ⊗ sxy) ⊗ sxy := by rw [← F.mul_assoc c c sxy]
        _ = (c ⊗ c) ⊗ (sxy ⊗ sxy) := F.mul_assoc _ _ _
    have hxy_expand : (x ⊞ y) ⊗ (x ⊞ y) = ((x ⊗ x) ⊞ (y ⊗ y)) ⊞ (two ⊗ (x ⊗ y)) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm y x]
      unfold two
      rw [right_distrib, F.one_mul]
      let a := x ⊗ x; let b := x ⊗ y; let d := y ⊗ y
      show (a ⊞ b) ⊞ (b ⊞ d) = (a ⊞ d) ⊞ (b ⊞ b)
      calc (a ⊞ b) ⊞ (b ⊞ d) = a ⊞ (b ⊞ (b ⊞ d)) := F.add_assoc _ _ _
        _ = a ⊞ ((b ⊞ b) ⊞ d) := by rw [F.add_assoc b b d]
        _ = a ⊞ (d ⊞ (b ⊞ b)) := by rw [F.add_comm (b ⊞ b) d]
        _ = (a ⊞ d) ⊞ (b ⊞ b) := (F.add_assoc _ _ _).symm
    have hlhs2 : (sx ⊗ sy) ⊗ (sx ⊗ sy) =
        (((x ⊗ x) ⊗ (y ⊗ y)) ⊞ ((c ⊗ c) ⊗ ((x ⊗ x) ⊞ (y ⊗ y)))) ⊞ ((c ⊗ c) ⊗ (c ⊗ c)) := by
      rw [hlhs, right_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
          F.mul_comm (x ⊗ x) (c ⊗ c)]
      let P := (x ⊗ x) ⊗ (y ⊗ y)
      let Q := (c ⊗ c) ⊗ (x ⊗ x)
      let R := (c ⊗ c) ⊗ (y ⊗ y)
      let S := (c ⊗ c) ⊗ (c ⊗ c)
      show (P ⊞ Q) ⊞ (R ⊞ S) = (P ⊞ (Q ⊞ R)) ⊞ S
      calc (P ⊞ Q) ⊞ (R ⊞ S) = ((P ⊞ Q) ⊞ R) ⊞ S := (F.add_assoc _ _ _).symm
        _ = (P ⊞ (Q ⊞ R)) ⊞ S := by rw [F.add_assoc P Q R]
    have hrhs2 : ((x ⊗ y) ⊞ (c ⊗ sxy)) ⊗ ((x ⊗ y) ⊞ (c ⊗ sxy)) =
        ((((x ⊗ x) ⊗ (y ⊗ y)) ⊞ ((c ⊗ c) ⊗ ((x ⊗ x) ⊞ (y ⊗ y)))) ⊞ ((c ⊗ c) ⊗ (c ⊗ c))) ⊞
        (((c ⊗ c) ⊗ (two ⊗ (x ⊗ y))) ⊞ (two ⊗ ((x ⊗ y) ⊗ (c ⊗ sxy)))) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm (c ⊗ sxy) (x ⊗ y),
          hxy_sq, hcs_sq, hxy_expand, F.left_distrib, F.left_distrib]
      unfold two
      rw [right_distrib, F.one_mul, right_distrib, F.one_mul]
      let P := (x ⊗ x) ⊗ (y ⊗ y)
      let U := (c ⊗ c) ⊗ ((x ⊗ x) ⊞ (y ⊗ y))
      let V := (c ⊗ c) ⊗ ((x ⊗ y) ⊞ (x ⊗ y))
      let W := (c ⊗ c) ⊗ (c ⊗ c)
      let Z := (x ⊗ y) ⊗ (c ⊗ sxy)
      show (P ⊞ Z) ⊞ (Z ⊞ ((U ⊞ V) ⊞ W)) = ((P ⊞ U) ⊞ W) ⊞ (V ⊞ (Z ⊞ Z))
      calc (P ⊞ Z) ⊞ (Z ⊞ ((U ⊞ V) ⊞ W))
          = P ⊞ (Z ⊞ (Z ⊞ ((U ⊞ V) ⊞ W))) := F.add_assoc _ _ _
        _ = P ⊞ ((Z ⊞ Z) ⊞ ((U ⊞ V) ⊞ W)) := by rw [F.add_assoc Z Z _]
        _ = P ⊞ (((U ⊞ V) ⊞ W) ⊞ (Z ⊞ Z)) := by rw [F.add_comm (Z ⊞ Z) _]
        _ = P ⊞ ((U ⊞ (V ⊞ W)) ⊞ (Z ⊞ Z)) := by rw [F.add_assoc U V W]
        _ = P ⊞ ((U ⊞ (W ⊞ V)) ⊞ (Z ⊞ Z)) := by rw [F.add_comm V W]
        _ = P ⊞ (((U ⊞ W) ⊞ V) ⊞ (Z ⊞ Z)) := by rw [← F.add_assoc U W V]
        _ = P ⊞ ((U ⊞ W) ⊞ (V ⊞ (Z ⊞ Z))) := by rw [F.add_assoc (U ⊞ W) V (Z ⊞ Z)]
        _ = (P ⊞ (U ⊞ W)) ⊞ (V ⊞ (Z ⊞ Z)) := (F.add_assoc _ _ _).symm
        _ = ((P ⊞ U) ⊞ W) ⊞ (V ⊞ (Z ⊞ Z)) := by rw [← F.add_assoc P U W]
    rw [hlhs2, hrhs2]
    have hrem1 : (𝟎 : α) ≼ (c ⊗ c) ⊗ (two ⊗ (x ⊗ y)) :=
      F.mul_nonneg _ _ (sq_nonneg c) (F.mul_nonneg _ _ (le_of_lt two_pos) (F.mul_nonneg _ _ hx hy))
    have hrem2 : (𝟎 : α) ≼ two ⊗ ((x ⊗ y) ⊗ (c ⊗ sxy)) :=
      F.mul_nonneg _ _ (le_of_lt two_pos)
        (F.mul_nonneg _ _ (F.mul_nonneg _ _ hx hy) (F.mul_nonneg _ _ hc hsxy))
    have hle := F.add_le_add_left (𝟎 : α)
      (((c ⊗ c) ⊗ (two ⊗ (x ⊗ y))) ⊞ (two ⊗ ((x ⊗ y) ⊗ (c ⊗ sxy))))
      ((((x ⊗ x) ⊗ (y ⊗ y)) ⊞ ((c ⊗ c) ⊗ ((x ⊗ x) ⊞ (y ⊗ y)))) ⊞ ((c ⊗ c) ⊗ (c ⊗ c)))
      (add_nonneg hrem1 hrem2)
    rw [add_zero] at hle
    exact hle
  have h2 : sx ⊞ sy ≼ c ⊞ sxy := by
    apply le_of_sq_le_sq (add_nonneg hsx hsy) (add_nonneg hc hsxy)
    have hlhs : (sx ⊞ sy) ⊗ (sx ⊞ sy) =
        (((x ⊗ x) ⊞ (y ⊗ y)) ⊞ (two ⊗ (c ⊗ c))) ⊞ (two ⊗ (sx ⊗ sy)) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm sy sx, hsx_sq, hsy_sq]
      unfold two
      rw [right_distrib, F.one_mul, right_distrib, F.one_mul]
      let X := x ⊗ x; let Y := y ⊗ y; let C := c ⊗ c; let M := sx ⊗ sy
      show ((X ⊞ C) ⊞ M) ⊞ (M ⊞ (Y ⊞ C)) = ((X ⊞ Y) ⊞ (C ⊞ C)) ⊞ (M ⊞ M)
      calc ((X ⊞ C) ⊞ M) ⊞ (M ⊞ (Y ⊞ C))
          = (X ⊞ C) ⊞ (M ⊞ (M ⊞ (Y ⊞ C))) := F.add_assoc _ _ _
        _ = (X ⊞ C) ⊞ ((M ⊞ M) ⊞ (Y ⊞ C)) := by rw [F.add_assoc M M _]
        _ = (X ⊞ C) ⊞ ((Y ⊞ C) ⊞ (M ⊞ M)) := by rw [F.add_comm (M ⊞ M) _]
        _ = ((X ⊞ C) ⊞ (Y ⊞ C)) ⊞ (M ⊞ M) := (F.add_assoc _ _ _).symm
        _ = (X ⊞ (C ⊞ (Y ⊞ C))) ⊞ (M ⊞ M) := by rw [F.add_assoc X C (Y ⊞ C)]
        _ = (X ⊞ ((Y ⊞ C) ⊞ C)) ⊞ (M ⊞ M) := by rw [F.add_comm C (Y ⊞ C)]
        _ = (X ⊞ (Y ⊞ (C ⊞ C))) ⊞ (M ⊞ M) := by rw [F.add_assoc Y C C]
        _ = ((X ⊞ Y) ⊞ (C ⊞ C)) ⊞ (M ⊞ M) := by rw [← F.add_assoc X Y (C ⊞ C)]
    have hrhs : (c ⊞ sxy) ⊗ (c ⊞ sxy) =
        (((x ⊗ x) ⊞ (y ⊗ y)) ⊞ (two ⊗ (c ⊗ c))) ⊞ (two ⊗ ((x ⊗ y) ⊞ (c ⊗ sxy))) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm sxy c, hsxy_sq]
      have hxy_expand : (x ⊞ y) ⊗ (x ⊞ y) = ((x ⊗ x) ⊞ (y ⊗ y)) ⊞ (two ⊗ (x ⊗ y)) := by
        rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm y x]
        unfold two; rw [right_distrib, F.one_mul]
        let a := x ⊗ x; let b := x ⊗ y; let d := y ⊗ y
        show (a ⊞ b) ⊞ (b ⊞ d) = (a ⊞ d) ⊞ (b ⊞ b)
        calc (a ⊞ b) ⊞ (b ⊞ d) = a ⊞ (b ⊞ (b ⊞ d)) := F.add_assoc _ _ _
          _ = a ⊞ ((b ⊞ b) ⊞ d) := by rw [F.add_assoc b b d]
          _ = a ⊞ (d ⊞ (b ⊞ b)) := by rw [F.add_comm (b ⊞ b) d]
          _ = (a ⊞ d) ⊞ (b ⊞ b) := (F.add_assoc _ _ _).symm
      rw [hxy_expand, F.left_distrib two (x ⊗ y) (c ⊗ sxy)]
      unfold two
      rw [right_distrib, F.one_mul, right_distrib, F.one_mul, right_distrib, F.one_mul]
      let XY := (x ⊗ x) ⊞ (y ⊗ y)
      let C := c ⊗ c
      let M1 := (x ⊗ y) ⊞ (x ⊗ y)
      let M2 := (c ⊗ sxy)
      show (C ⊞ M2) ⊞ (M2 ⊞ ((XY ⊞ M1) ⊞ C)) = (XY ⊞ (C ⊞ C)) ⊞ (M1 ⊞ (M2 ⊞ M2))
      calc (C ⊞ M2) ⊞ (M2 ⊞ ((XY ⊞ M1) ⊞ C))
          = C ⊞ (M2 ⊞ (M2 ⊞ ((XY ⊞ M1) ⊞ C))) := F.add_assoc _ _ _
        _ = C ⊞ ((M2 ⊞ M2) ⊞ ((XY ⊞ M1) ⊞ C)) := by rw [F.add_assoc M2 M2 _]
        _ = C ⊞ (((XY ⊞ M1) ⊞ C) ⊞ (M2 ⊞ M2)) := by rw [F.add_comm (M2 ⊞ M2) _]
        _ = (C ⊞ ((XY ⊞ M1) ⊞ C)) ⊞ (M2 ⊞ M2) := (F.add_assoc _ _ _).symm
        _ = (((XY ⊞ M1) ⊞ C) ⊞ C) ⊞ (M2 ⊞ M2) := by rw [F.add_comm C ((XY ⊞ M1) ⊞ C)]
        _ = ((XY ⊞ M1) ⊞ (C ⊞ C)) ⊞ (M2 ⊞ M2) := by rw [F.add_assoc (XY ⊞ M1) C C]
        _ = (XY ⊞ (M1 ⊞ (C ⊞ C))) ⊞ (M2 ⊞ M2) := by rw [F.add_assoc XY M1 (C ⊞ C)]
        _ = (XY ⊞ ((C ⊞ C) ⊞ M1)) ⊞ (M2 ⊞ M2) := by rw [F.add_comm M1 (C ⊞ C)]
        _ = ((XY ⊞ (C ⊞ C)) ⊞ M1) ⊞ (M2 ⊞ M2) := by rw [← F.add_assoc XY (C ⊞ C) M1]
        _ = (XY ⊞ (C ⊞ C)) ⊞ (M1 ⊞ (M2 ⊞ M2)) := F.add_assoc _ _ _
    rw [hlhs, hrhs]
    exact F.add_le_add_left _ _ _ (mul_le_mul_of_nonneg_left h1 (le_of_lt two_pos))
  have hdiff := sub_nonneg_of_le h2
  apply le_of_sub_nonneg
  have heq :
      (((x ⊞ c) ⊟ sx) ⊞ ((y ⊞ c) ⊟ sy)) ⊟ (((x ⊞ y) ⊞ c) ⊟ sxy) = (c ⊞ sxy) ⊟ (sx ⊞ sy) := by
    unfold sub
    rw [neg_add, neg_add, neg_add, neg_add, neg_neg]
    let A := (x ⊞ c) ⊞ (⊖ sx)
    let B := (y ⊞ c) ⊞ (⊖ sy)
    show (A ⊞ B) ⊞ ((((⊖ x) ⊞ (⊖ y)) ⊞ (⊖ c)) ⊞ sxy) = (c ⊞ sxy) ⊞ ((⊖ sx) ⊞ (⊖ sy))
    calc (A ⊞ B) ⊞ ((((⊖ x) ⊞ (⊖ y)) ⊞ (⊖ c)) ⊞ sxy)
        = ((((x ⊞ y) ⊞ c) ⊞ c) ⊞ ((⊖ sx) ⊞ (⊖ sy))) ⊞ ((((⊖ x) ⊞ (⊖ y)) ⊞ (⊖ c)) ⊞ sxy) := by
          congr 1
          calc ((x ⊞ c) ⊞ (⊖ sx)) ⊞ ((y ⊞ c) ⊞ (⊖ sy))
              = (x ⊞ c) ⊞ ((⊖ sx) ⊞ ((y ⊞ c) ⊞ (⊖ sy))) := F.add_assoc _ _ _
            _ = (x ⊞ c) ⊞ (((y ⊞ c) ⊞ (⊖ sy)) ⊞ (⊖ sx)) := by rw [F.add_comm (⊖ sx) _]
            _ = (x ⊞ c) ⊞ ((y ⊞ c) ⊞ ((⊖ sy) ⊞ (⊖ sx))) := by rw [F.add_assoc (y ⊞ c)]
            _ = ((x ⊞ c) ⊞ (y ⊞ c)) ⊞ ((⊖ sy) ⊞ (⊖ sx)) := (F.add_assoc _ _ _).symm
            _ = ((x ⊞ c) ⊞ (y ⊞ c)) ⊞ ((⊖ sx) ⊞ (⊖ sy)) := by rw [F.add_comm (⊖ sy) (⊖ sx)]
            _ = (((x ⊞ y) ⊞ c) ⊞ c) ⊞ ((⊖ sx) ⊞ (⊖ sy)) := by
                congr 1
                calc (x ⊞ c) ⊞ (y ⊞ c) = x ⊞ (c ⊞ (y ⊞ c)) := F.add_assoc _ _ _
                  _ = x ⊞ ((y ⊞ c) ⊞ c) := by rw [F.add_comm c (y ⊞ c)]
                  _ = x ⊞ (y ⊞ (c ⊞ c)) := by rw [F.add_assoc y c c]
                  _ = (x ⊞ y) ⊞ (c ⊞ c) := (F.add_assoc _ _ _).symm
                  _ = ((x ⊞ y) ⊞ c) ⊞ c := (F.add_assoc _ _ _).symm
      _ = (c ⊞ sxy) ⊞ ((⊖ sx) ⊞ (⊖ sy)) := by
          let K := (x ⊞ y) ⊞ c
          let M := (⊖ sx) ⊞ (⊖ sy)
          let NK := ((⊖ x) ⊞ (⊖ y)) ⊞ (⊖ c)
          have hK : K ⊞ NK = (𝟎 : α) := by
            show ((x ⊞ y) ⊞ c) ⊞ (((⊖ x) ⊞ (⊖ y)) ⊞ (⊖ c)) = (𝟎 : α)
            have hnegK : (((⊖ x) ⊞ (⊖ y)) ⊞ (⊖ c)) = ⊖ ((x ⊞ y) ⊞ c) := by
              rw [neg_add, neg_add]
            rw [hnegK, add_right_neg]
          show ((K ⊞ c) ⊞ M) ⊞ (NK ⊞ sxy) = (c ⊞ sxy) ⊞ M
          calc ((K ⊞ c) ⊞ M) ⊞ (NK ⊞ sxy)
              = (K ⊞ (c ⊞ M)) ⊞ (NK ⊞ sxy) := by rw [F.add_assoc K c M]
            _ = ((K ⊞ (c ⊞ M)) ⊞ NK) ⊞ sxy := (F.add_assoc _ _ _).symm
            _ = (K ⊞ ((c ⊞ M) ⊞ NK)) ⊞ sxy := by rw [F.add_assoc K (c ⊞ M) NK]
            _ = (K ⊞ (NK ⊞ (c ⊞ M))) ⊞ sxy := by rw [F.add_comm (c ⊞ M) NK]
            _ = ((K ⊞ NK) ⊞ (c ⊞ M)) ⊞ sxy := by rw [← F.add_assoc K NK (c ⊞ M)]
            _ = (c ⊞ M) ⊞ sxy := by rw [hK, F.zero_add]
            _ = c ⊞ (M ⊞ sxy) := F.add_assoc _ _ _
            _ = c ⊞ (sxy ⊞ M) := by rw [F.add_comm M sxy]
            _ = (c ⊞ sxy) ⊞ M := (F.add_assoc _ _ _).symm
  rw [heq]
  exact hdiff

/-- Commuting Eq. (51) exact constant `c_comm = 1/2` for arbitrary `n` nonnegative scalars:
    given `a : Fin n -> α` nonnegative and `s >= 0` with `s^2 = sum_j a_j^2`,
    and any index `m : Fin n`:
    `sum_j a_j - s <= sum_{j != m} a_j`. Taking `m` maximal gives
    `sum_{j != m} a_j = sum_{j != m} min(a_j, a_m) <= (1/2) sum_{j<k} (a_j + a_k - |a_j - a_k|)`. -/
theorem commuting_eq51_scalar {n : Nat} (a : Fin n → α) (ha : ∀ j, (𝟎 : α) ≼ a j)
    (s : α) (hs : (𝟎 : α) ≼ s) (hs_sq : s ⊗ s = finSum n (fun j => a j ⊗ a j))
    (m : Fin n) :
    finSum n a ⊟ s ≼ finSum n (fun j => if j = m then (𝟎 : α) else a j) := by
  have ham_le_s : a m ≼ s := by
    apply le_of_sq_le_sq (ha m) hs
    rw [hs_sq]
    have hsplit : ∀ (k : Nat) (f : Fin k → α) (hf : ∀ i, (𝟎 : α) ≼ f i) (idx : Fin k),
        f idx ≼ finSum k f := by
      intro k
      induction k with
      | zero => intro _ _ idx; exact Fin.elim0 idx
      | succ k ih =>
        intro f hf idx
        unfold finSum
        cases idx using Fin.lastCases with
        | last =>
          have h0 : (𝟎 : α) ≼ finSum k (fun i => f i.castSucc) :=
            finSum_nonneg (fun i => hf i.castSucc)
          have h1 := add_le_add_right (f (Fin.last k)) h0
          rw [F.zero_add] at h1; exact h1
        | cast j =>
          have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) j
          have h2 := add_le_add h1 (hf (Fin.last k))
          rw [add_zero] at h2; exact h2
    exact hsplit n (fun j => a j ⊗ a j) (fun j => sq_nonneg (a j)) m
  have hcast_ne_last : ∀ {k : Nat} (i : Fin k), i.castSucc ≠ Fin.last k := by
    intro k i h
    have hval : i.val = k := congrArg Fin.val h
    exact Nat.ne_of_lt i.isLt hval
  have hdecomp : ∀ (k : Nat) (f : Fin k → α) (idx : Fin k),
      finSum k f = f idx ⊞ finSum k (fun j => if j = idx then (𝟎 : α) else f j) := by
    intro k
    induction k with
    | zero => intro _ idx; exact Fin.elim0 idx
    | succ k ih =>
      intro f idx
      unfold finSum
      cases idx using Fin.lastCases with
      | last =>
        have hcongr : finSum k (fun i => if i.castSucc = Fin.last k then (𝟎 : α) else f i.castSucc) =
            finSum k (fun i => f i.castSucc) := by
          apply finSum_congr
          intro i
          simp [hcast_ne_last i]
        simp only [↓reduceIte]
        rw [hcongr, add_zero, F.add_comm]
      | cast j =>
        have hne : Fin.last k ≠ j.castSucc := (hcast_ne_last j).symm
        simp only [hne, ↓reduceIte]
        have hcongr : finSum k (fun i => if i.castSucc = j.castSucc then (𝟎 : α) else f i.castSucc) =
            finSum k (fun i => if i = j then (𝟎 : α) else f i.castSucc) := by
          apply finSum_congr
          intro i
          have hiff : (i.castSucc = j.castSucc) ↔ (i = j) :=
            ⟨Fin.castSucc_inj.mp, congrArg Fin.castSucc⟩
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, hiff]
        rw [hcongr, ih (fun i => f i.castSucc) j, F.add_assoc]
  rw [hdecomp n a m]
  let R := finSum n (fun j => if j = m then (𝟎 : α) else a j)
  show (a m ⊞ R) ⊟ s ≼ R
  have h1 := add_le_add_right R ham_le_s
  have h2 := add_le_add_right (⊖ s) h1
  have h3 : (s ⊞ R) ⊞ (⊖ s) = R := by
    rw [F.add_comm s R, F.add_assoc, add_right_neg, add_zero]
  rw [h3] at h2
  exact h2

end CoreIdentities
end AKConjecture8

