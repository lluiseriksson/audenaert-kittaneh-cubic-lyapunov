import AKConjecture8.OrdField
import AKConjecture8.CoreIdentities

/-!
# Finite-Dimensional Matrix Core for Audenaert-Kittaneh Conjecture 8 (Pure Init)

Formally proves over any ordered field `[OrdField α]` and arbitrary finite dimensions:
1. `weighted_cauchy_schwarz_fin` and `weighted_cauchy_schwarz_fin2`:
   Nonnegative-weight Cauchy-Schwarz inequalities without square roots.
2. `lyapunov_norm_WX_plus_XW`, `lyapunov_inner_X2_WX_plus_XW`, `cs1_weighted_lyapunov`:
   Exact weighted Lyapunov identities and CS1 for arbitrary symmetric `N x N` matrices.
3. `cs2_spectral_trace_ineq`:
   CS2 (`(Tr(W^{-1} X^2))^2 <= Tr(W^{-1} X^2 W^{-1} X) * Tr(X)`) from any
   nonnegative spectral decomposition `X = U diag(lam) U^T`.
4. `master_cubic_lyapunov_theorem` (Theorem 1.2, arbitrary `N`):
   `T_W - S <= T_W^3 / (2 S^2) - T_W / 2 <= Phi_W(X^2) - T_W / 2`.
5. `binary_harmonic_parseval_theorem` (Theorem 1.3 / Lemma 4.1 binary bridge, arbitrary `na, nb`):
   `Q(A, B) <= 2 sum_i a_i p_i + 2 sum_k b_k q_k`.
6. `lyapunov_trace_identity`, `bipartite_lyapunov_offdiag_bound`, and
   `binary_block_lyapunov_theorem` (Theorem 1.4 binary contraction bound, arbitrary `na, nb`):
   `Q_E <= 4 * (sum_i a_i + sum_k b_k - Tr(X_A) - Tr(X_B))`.
-/

namespace AKConjecture8

section FiniteMatrixCore
variable {α : Type} [F : OrdField α]

/-! ### Weighted Finite-Sum Cauchy-Schwarz (Zero Square Roots) -/

/-- 1D weighted Cauchy-Schwarz inequality over `Fin n` for nonnegative weights `p i >= 0`. -/
theorem weighted_cauchy_schwarz_fin (n : Nat) (p u v : Fin n → α)
    (hp : ∀ i, (𝟎 : α) ≼ p i) :
    (finSum n (fun i => p i ⊗ (u i ⊗ v i))) ⊗ (finSum n (fun i => p i ⊗ (u i ⊗ v i))) ≼
      (finSum n (fun i => p i ⊗ (u i ⊗ u i))) ⊗ (finSum n (fun i => p i ⊗ (v i ⊗ v i))) := by
  let D := finSum n (fun i => finSum n (fun j =>
    (p i ⊗ p j) ⊗ (((u i ⊗ v j) ⊟ (u j ⊗ v i)) ⊗ ((u i ⊗ v j) ⊟ (u j ⊗ v i)))))
  have hD_nonneg : (𝟎 : α) ≼ D :=
    finSum_nonneg (fun i => finSum_nonneg (fun j =>
      F.mul_nonneg _ _ (F.mul_nonneg _ _ (hp i) (hp j)) (sq_nonneg _)))
  have hsq : ∀ a b : α, (a ⊟ b) ⊗ (a ⊟ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊟ ((a ⊗ b) ⊞ (a ⊗ b)) := by
    intro a b
    rw [sub_mul, mul_sub, mul_sub, F.mul_comm b a]
    let x := a ⊗ a; let y := a ⊗ b; let z := b ⊗ b
    show (x ⊟ y) ⊟ (y ⊟ z) = (x ⊞ z) ⊟ (y ⊞ y)
    unfold sub
    rw [neg_add, neg_add, neg_neg]
    calc (x ⊞ (⊖ y)) ⊞ ((⊖ y) ⊞ z)
        = ((x ⊞ (⊖ y)) ⊞ (⊖ y)) ⊞ z := (F.add_assoc _ _ _).symm
      _ = (x ⊞ ((⊖ y) ⊞ (⊖ y))) ⊞ z := by rw [F.add_assoc x (⊖ y) (⊖ y)]
      _ = x ⊞ (((⊖ y) ⊞ (⊖ y)) ⊞ z) := F.add_assoc _ _ _
      _ = x ⊞ (z ⊞ ((⊖ y) ⊞ (⊖ y))) := by rw [F.add_comm _ z]
      _ = (x ⊞ z) ⊞ ((⊖ y) ⊞ (⊖ y)) := (F.add_assoc _ _ _).symm
  let Suu := finSum n (fun i => p i ⊗ (u i ⊗ u i))
  let Svv := finSum n (fun i => p i ⊗ (v i ⊗ v i))
  let Suv := finSum n (fun i => p i ⊗ (u i ⊗ v i))
  have hterm : ∀ i j : Fin n,
      (p i ⊗ p j) ⊗ (((u i ⊗ v j) ⊟ (u j ⊗ v i)) ⊗ ((u i ⊗ v j) ⊟ (u j ⊗ v i))) =
      (((p i ⊗ (u i ⊗ u i)) ⊗ (p j ⊗ (v j ⊗ v j))) ⊞
       ((p j ⊗ (u j ⊗ u j)) ⊗ (p i ⊗ (v i ⊗ v i)))) ⊟
      (((p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j))) ⊞
       ((p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j)))) := by
    intro i j
    rw [hsq, mul_sub, F.left_distrib, F.left_distrib]
    have t1 : (p i ⊗ p j) ⊗ ((u i ⊗ v j) ⊗ (u i ⊗ v j)) =
        (p i ⊗ (u i ⊗ u i)) ⊗ (p j ⊗ (v j ⊗ v j)) := by
      have h1 : (u i ⊗ v j) ⊗ (u i ⊗ v j) = (u i ⊗ u i) ⊗ (v j ⊗ v j) := by
        calc (u i ⊗ v j) ⊗ (u i ⊗ v j) = ((u i ⊗ v j) ⊗ u i) ⊗ v j := (F.mul_assoc _ _ _).symm
          _ = (u i ⊗ (v j ⊗ u i)) ⊗ v j := by rw [F.mul_assoc (u i) (v j) (u i)]
          _ = (u i ⊗ (u i ⊗ v j)) ⊗ v j := by rw [F.mul_comm (v j) (u i)]
          _ = ((u i ⊗ u i) ⊗ v j) ⊗ v j := by rw [← F.mul_assoc (u i) (u i) (v j)]
          _ = (u i ⊗ u i) ⊗ (v j ⊗ v j) := F.mul_assoc _ _ _
      rw [h1]
      calc (p i ⊗ p j) ⊗ ((u i ⊗ u i) ⊗ (v j ⊗ v j))
          = ((p i ⊗ p j) ⊗ (u i ⊗ u i)) ⊗ (v j ⊗ v j) := (F.mul_assoc _ _ _).symm
        _ = (p i ⊗ (p j ⊗ (u i ⊗ u i))) ⊗ (v j ⊗ v j) := by rw [F.mul_assoc (p i) (p j)]
        _ = (p i ⊗ ((u i ⊗ u i) ⊗ p j)) ⊗ (v j ⊗ v j) := by rw [F.mul_comm (p j) (u i ⊗ u i)]
        _ = ((p i ⊗ (u i ⊗ u i)) ⊗ p j) ⊗ (v j ⊗ v j) := by rw [← F.mul_assoc (p i) (u i ⊗ u i)]
        _ = (p i ⊗ (u i ⊗ u i)) ⊗ (p j ⊗ (v j ⊗ v j)) := F.mul_assoc _ _ _
    have t2 : (p i ⊗ p j) ⊗ ((u j ⊗ v i) ⊗ (u j ⊗ v i)) =
        (p j ⊗ (u j ⊗ u j)) ⊗ (p i ⊗ (v i ⊗ v i)) := by
      rw [F.mul_comm (p i) (p j)]
      have h1 : (u j ⊗ v i) ⊗ (u j ⊗ v i) = (u j ⊗ u j) ⊗ (v i ⊗ v i) := by
        calc (u j ⊗ v i) ⊗ (u j ⊗ v i) = ((u j ⊗ v i) ⊗ u j) ⊗ v i := (F.mul_assoc _ _ _).symm
          _ = (u j ⊗ (v i ⊗ u j)) ⊗ v i := by rw [F.mul_assoc (u j) (v i) (u j)]
          _ = (u j ⊗ (u j ⊗ v i)) ⊗ v i := by rw [F.mul_comm (v i) (u j)]
          _ = ((u j ⊗ u j) ⊗ v i) ⊗ v i := by rw [← F.mul_assoc (u j) (u j) (v i)]
          _ = (u j ⊗ u j) ⊗ (v i ⊗ v i) := F.mul_assoc _ _ _
      rw [h1]
      calc (p j ⊗ p i) ⊗ ((u j ⊗ u j) ⊗ (v i ⊗ v i))
          = ((p j ⊗ p i) ⊗ (u j ⊗ u j)) ⊗ (v i ⊗ v i) := (F.mul_assoc _ _ _).symm
        _ = (p j ⊗ (p i ⊗ (u j ⊗ u j))) ⊗ (v i ⊗ v i) := by rw [F.mul_assoc (p j) (p i)]
        _ = (p j ⊗ ((u j ⊗ u j) ⊗ p i)) ⊗ (v i ⊗ v i) := by rw [F.mul_comm (p i) (u j ⊗ u j)]
        _ = ((p j ⊗ (u j ⊗ u j)) ⊗ p i) ⊗ (v i ⊗ v i) := by rw [← F.mul_assoc (p j) (u j ⊗ u j)]
        _ = (p j ⊗ (u j ⊗ u j)) ⊗ (p i ⊗ (v i ⊗ v i)) := F.mul_assoc _ _ _
    have t3 : (p i ⊗ p j) ⊗ ((u i ⊗ v j) ⊗ (u j ⊗ v i)) =
        (p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j)) := by
      have h1 : (u i ⊗ v j) ⊗ (u j ⊗ v i) = (u i ⊗ v i) ⊗ (u j ⊗ v j) := by
        calc (u i ⊗ v j) ⊗ (u j ⊗ v i)
            = (u i ⊗ v j) ⊗ (v i ⊗ u j) := by rw [F.mul_comm (u j) (v i)]
          _ = ((u i ⊗ v j) ⊗ v i) ⊗ u j := (F.mul_assoc _ _ _).symm
          _ = (u i ⊗ (v j ⊗ v i)) ⊗ u j := by rw [F.mul_assoc (u i) (v j) (v i)]
          _ = (u i ⊗ (v i ⊗ v j)) ⊗ u j := by rw [F.mul_comm (v j) (v i)]
          _ = ((u i ⊗ v i) ⊗ v j) ⊗ u j := by rw [← F.mul_assoc (u i) (v i) (v j)]
          _ = (u i ⊗ v i) ⊗ (v j ⊗ u j) := F.mul_assoc _ _ _
          _ = (u i ⊗ v i) ⊗ (u j ⊗ v j) := by rw [F.mul_comm (v j) (u j)]
      rw [h1]
      calc (p i ⊗ p j) ⊗ ((u i ⊗ v i) ⊗ (u j ⊗ v j))
          = ((p i ⊗ p j) ⊗ (u i ⊗ v i)) ⊗ (u j ⊗ v j) := (F.mul_assoc _ _ _).symm
        _ = (p i ⊗ (p j ⊗ (u i ⊗ v i))) ⊗ (u j ⊗ v j) := by rw [F.mul_assoc (p i) (p j)]
        _ = (p i ⊗ ((u i ⊗ v i) ⊗ p j)) ⊗ (u j ⊗ v j) := by rw [F.mul_comm (p j) (u i ⊗ v i)]
        _ = ((p i ⊗ (u i ⊗ v i)) ⊗ p j) ⊗ (u j ⊗ v j) := by rw [← F.mul_assoc (p i) (u i ⊗ v i)]
        _ = (p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j)) := F.mul_assoc _ _ _
    rw [t1, t2, t3]
  have hD_eq : D = two ⊗ ((Suu ⊗ Svv) ⊟ (Suv ⊗ Suv)) := by
    have h1 : D = (finSum n (fun i => finSum n (fun j =>
        ((p i ⊗ (u i ⊗ u i)) ⊗ (p j ⊗ (v j ⊗ v j))) ⊞
        ((p j ⊗ (u j ⊗ u j)) ⊗ (p i ⊗ (v i ⊗ v i)))))) ⊟
      (finSum n (fun i => finSum n (fun j =>
        ((p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j))) ⊞
        ((p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j)))))) := by
      show finSum n _ = _
      rw [finSum_congr (fun i => finSum_congr (fun j => hterm i j))]
      rw [finSum_congr (fun i => finSum_sub n _ _), finSum_sub n _ _]
    have hP1 : finSum n (fun i => finSum n (fun j =>
        (p i ⊗ (u i ⊗ u i)) ⊗ (p j ⊗ (v j ⊗ v j)))) = Suu ⊗ Svv := by
      rw [finSum_congr (fun i => finSum_mul_left n (p i ⊗ (u i ⊗ u i)) (fun j => p j ⊗ (v j ⊗ v j)))]
      rw [finSum_mul_right]
    have hP2 : finSum n (fun i => finSum n (fun j =>
        (p j ⊗ (u j ⊗ u j)) ⊗ (p i ⊗ (v i ⊗ v i)))) = Suu ⊗ Svv := by
      rw [finSum_comm]
      exact hP1
    have hCross : finSum n (fun i => finSum n (fun j =>
        (p i ⊗ (u i ⊗ v i)) ⊗ (p j ⊗ (u j ⊗ v j)))) = Suv ⊗ Suv := by
      rw [finSum_congr (fun i => finSum_mul_left n (p i ⊗ (u i ⊗ v i)) (fun j => p j ⊗ (u j ⊗ v j)))]
      rw [finSum_mul_right]
    rw [h1]
    rw [finSum_congr (fun i => finSum_add n _ _), finSum_add, hP1, hP2]
    rw [finSum_congr (fun i => finSum_add n _ _), finSum_add, hCross]
    unfold two
    rw [right_distrib, F.one_mul]
    let A := Suu ⊗ Svv
    let B := Suv ⊗ Suv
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

/-- 2D weighted Cauchy-Schwarz inequality over `Fin m x Fin n` for nonnegative weights `p i j >= 0`. -/
theorem weighted_cauchy_schwarz_fin2 (m n : Nat) (p u v : Fin m → Fin n → α)
    (hp : ∀ i j, (𝟎 : α) ≼ p i j) :
    (finSum m (fun i => finSum n (fun j => p i j ⊗ (u i j ⊗ v i j)))) ⊗
      (finSum m (fun i => finSum n (fun j => p i j ⊗ (u i j ⊗ v i j)))) ≼
    (finSum m (fun i => finSum n (fun j => p i j ⊗ (u i j ⊗ u i j)))) ⊗
      (finSum m (fun i => finSum n (fun j => p i j ⊗ (v i j ⊗ v i j)))) := by
  let Suu := finSum m (fun i => finSum n (fun j => p i j ⊗ (u i j ⊗ u i j)))
  let Svv := finSum m (fun i => finSum n (fun j => p i j ⊗ (v i j ⊗ v i j)))
  let Suv := finSum m (fun i => finSum n (fun j => p i j ⊗ (u i j ⊗ v i j)))
  let D := finSum m (fun i1 => finSum n (fun j1 => finSum m (fun i2 => finSum n (fun j2 =>
    (p i1 j1 ⊗ p i2 j2) ⊗
      (((u i1 j1 ⊗ v i2 j2) ⊟ (u i2 j2 ⊗ v i1 j1)) ⊗
       ((u i1 j1 ⊗ v i2 j2) ⊟ (u i2 j2 ⊗ v i1 j1)))))))
  have hD_nonneg : (𝟎 : α) ≼ D :=
    finSum_nonneg (fun i1 => finSum_nonneg (fun j1 => finSum_nonneg (fun i2 => finSum_nonneg (fun j2 =>
      F.mul_nonneg _ _ (F.mul_nonneg _ _ (hp i1 j1) (hp i2 j2)) (sq_nonneg _)))))
  have hsq : ∀ a b : α, (a ⊟ b) ⊗ (a ⊟ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊟ ((a ⊗ b) ⊞ (a ⊗ b)) := by
    intro a b
    rw [sub_mul, mul_sub, mul_sub, F.mul_comm b a]
    let x := a ⊗ a; let y := a ⊗ b; let z := b ⊗ b
    show (x ⊟ y) ⊟ (y ⊟ z) = (x ⊞ z) ⊟ (y ⊞ y)
    unfold sub; rw [neg_add, neg_add, neg_neg]
    calc (x ⊞ (⊖ y)) ⊞ ((⊖ y) ⊞ z)
        = ((x ⊞ (⊖ y)) ⊞ (⊖ y)) ⊞ z := (F.add_assoc _ _ _).symm
      _ = (x ⊞ ((⊖ y) ⊞ (⊖ y))) ⊞ z := by rw [F.add_assoc x (⊖ y) (⊖ y)]
      _ = x ⊞ (((⊖ y) ⊞ (⊖ y)) ⊞ z) := F.add_assoc _ _ _
      _ = x ⊞ (z ⊞ ((⊖ y) ⊞ (⊖ y))) := by rw [F.add_comm _ z]
      _ = (x ⊞ z) ⊞ ((⊖ y) ⊞ (⊖ y)) := (F.add_assoc _ _ _).symm
  have hterm : ∀ i1 j1 i2 j2,
      (p i1 j1 ⊗ p i2 j2) ⊗
        (((u i1 j1 ⊗ v i2 j2) ⊟ (u i2 j2 ⊗ v i1 j1)) ⊗
         ((u i1 j1 ⊗ v i2 j2) ⊟ (u i2 j2 ⊗ v i1 j1))) =
      (((p i1 j1 ⊗ (u i1 j1 ⊗ u i1 j1)) ⊗ (p i2 j2 ⊗ (v i2 j2 ⊗ v i2 j2))) ⊞
       ((p i2 j2 ⊗ (u i2 j2 ⊗ u i2 j2)) ⊗ (p i1 j1 ⊗ (v i1 j1 ⊗ v i1 j1)))) ⊟
      (((p i1 j1 ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ (p i2 j2 ⊗ (u i2 j2 ⊗ v i2 j2))) ⊞
       ((p i1 j1 ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ (p i2 j2 ⊗ (u i2 j2 ⊗ v i2 j2)))) := by
    intro i1 j1 i2 j2
    rw [hsq, mul_sub, F.left_distrib, F.left_distrib]
    have rearr : ∀ pa pb ua ub va vb : α,
        (pa ⊗ pb) ⊗ ((ua ⊗ vb) ⊗ (ua ⊗ vb)) = (pa ⊗ (ua ⊗ ua)) ⊗ (pb ⊗ (vb ⊗ vb)) := by
      intro pa pb ua ub va vb
      have _ := ub; have _ := va
      have h1 : (ua ⊗ vb) ⊗ (ua ⊗ vb) = (ua ⊗ ua) ⊗ (vb ⊗ vb) := by
        calc (ua ⊗ vb) ⊗ (ua ⊗ vb) = ((ua ⊗ vb) ⊗ ua) ⊗ vb := (F.mul_assoc _ _ _).symm
          _ = (ua ⊗ (vb ⊗ ua)) ⊗ vb := by rw [F.mul_assoc ua vb ua]
          _ = (ua ⊗ (ua ⊗ vb)) ⊗ vb := by rw [F.mul_comm vb ua]
          _ = ((ua ⊗ ua) ⊗ vb) ⊗ vb := by rw [← F.mul_assoc ua ua vb]
          _ = (ua ⊗ ua) ⊗ (vb ⊗ vb) := F.mul_assoc _ _ _
      rw [h1]
      calc (pa ⊗ pb) ⊗ ((ua ⊗ ua) ⊗ (vb ⊗ vb))
          = ((pa ⊗ pb) ⊗ (ua ⊗ ua)) ⊗ (vb ⊗ vb) := (F.mul_assoc _ _ _).symm
        _ = (pa ⊗ (pb ⊗ (ua ⊗ ua))) ⊗ (vb ⊗ vb) := by rw [F.mul_assoc pa pb]
        _ = (pa ⊗ ((ua ⊗ ua) ⊗ pb)) ⊗ (vb ⊗ vb) := by rw [F.mul_comm pb (ua ⊗ ua)]
        _ = ((pa ⊗ (ua ⊗ ua)) ⊗ pb) ⊗ (vb ⊗ vb) := by rw [← F.mul_assoc pa (ua ⊗ ua)]
        _ = (pa ⊗ (ua ⊗ ua)) ⊗ (pb ⊗ (vb ⊗ vb)) := F.mul_assoc _ _ _
    have t1 := rearr (p i1 j1) (p i2 j2) (u i1 j1) (u i2 j2) (v i1 j1) (v i2 j2)
    have t2 : (p i1 j1 ⊗ p i2 j2) ⊗ ((u i2 j2 ⊗ v i1 j1) ⊗ (u i2 j2 ⊗ v i1 j1)) =
        (p i2 j2 ⊗ (u i2 j2 ⊗ u i2 j2)) ⊗ (p i1 j1 ⊗ (v i1 j1 ⊗ v i1 j1)) := by
      rw [F.mul_comm (p i1 j1) (p i2 j2)]
      exact rearr (p i2 j2) (p i1 j1) (u i2 j2) (u i1 j1) (v i2 j2) (v i1 j1)
    have t3 : (p i1 j1 ⊗ p i2 j2) ⊗ ((u i1 j1 ⊗ v i2 j2) ⊗ (u i2 j2 ⊗ v i1 j1)) =
        (p i1 j1 ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ (p i2 j2 ⊗ (u i2 j2 ⊗ v i2 j2)) := by
      have h1 : (u i1 j1 ⊗ v i2 j2) ⊗ (u i2 j2 ⊗ v i1 j1) =
          (u i1 j1 ⊗ v i1 j1) ⊗ (u i2 j2 ⊗ v i2 j2) := by
        calc (u i1 j1 ⊗ v i2 j2) ⊗ (u i2 j2 ⊗ v i1 j1)
            = (u i1 j1 ⊗ v i2 j2) ⊗ (v i1 j1 ⊗ u i2 j2) := by rw [F.mul_comm (u i2 j2) (v i1 j1)]
          _ = ((u i1 j1 ⊗ v i2 j2) ⊗ v i1 j1) ⊗ u i2 j2 := (F.mul_assoc _ _ _).symm
          _ = (u i1 j1 ⊗ (v i2 j2 ⊗ v i1 j1)) ⊗ u i2 j2 := by rw [F.mul_assoc (u i1 j1)]
          _ = (u i1 j1 ⊗ (v i1 j1 ⊗ v i2 j2)) ⊗ u i2 j2 := by rw [F.mul_comm (v i2 j2) (v i1 j1)]
          _ = ((u i1 j1 ⊗ v i1 j1) ⊗ v i2 j2) ⊗ u i2 j2 := by rw [← F.mul_assoc (u i1 j1)]
          _ = (u i1 j1 ⊗ v i1 j1) ⊗ (v i2 j2 ⊗ u i2 j2) := F.mul_assoc _ _ _
          _ = (u i1 j1 ⊗ v i1 j1) ⊗ (u i2 j2 ⊗ v i2 j2) := by rw [F.mul_comm (v i2 j2) (u i2 j2)]
      rw [h1]
      calc (p i1 j1 ⊗ p i2 j2) ⊗ ((u i1 j1 ⊗ v i1 j1) ⊗ (u i2 j2 ⊗ v i2 j2))
          = ((p i1 j1 ⊗ p i2 j2) ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ (u i2 j2 ⊗ v i2 j2) := (F.mul_assoc _ _ _).symm
        _ = (p i1 j1 ⊗ (p i2 j2 ⊗ (u i1 j1 ⊗ v i1 j1))) ⊗ (u i2 j2 ⊗ v i2 j2) := by rw [F.mul_assoc (p i1 j1)]
        _ = (p i1 j1 ⊗ ((u i1 j1 ⊗ v i1 j1) ⊗ p i2 j2)) ⊗ (u i2 j2 ⊗ v i2 j2) := by rw [F.mul_comm (p i2 j2)]
        _ = ((p i1 j1 ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ p i2 j2) ⊗ (u i2 j2 ⊗ v i2 j2) := by rw [← F.mul_assoc (p i1 j1)]
        _ = (p i1 j1 ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ (p i2 j2 ⊗ (u i2 j2 ⊗ v i2 j2)) := F.mul_assoc _ _ _
    rw [t1, t2, t3]
  have hfactor : ∀ (A B : Fin m → Fin n → α),
      finSum m (fun i1 => finSum n (fun j1 => finSum m (fun i2 => finSum n (fun j2 =>
        A i1 j1 ⊗ B i2 j2)))) =
      (finSum m (fun i => finSum n (fun j => A i j))) ⊗
      (finSum m (fun i => finSum n (fun j => B i j))) := by
    intro A B
    have hi : ∀ i1 j1, finSum m (fun i2 => finSum n (fun j2 => A i1 j1 ⊗ B i2 j2)) =
        A i1 j1 ⊗ finSum m (fun i2 => finSum n (fun j2 => B i2 j2)) := fun i1 j1 => by
      rw [finSum_congr (fun i2 => finSum_mul_left n (A i1 j1) (fun j2 => B i2 j2))]
      rw [finSum_mul_left]
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => hi i1 j1))]
    rw [finSum_congr (fun i1 => finSum_mul_right n _ _), finSum_mul_right]
  have hP1 : finSum m (fun i1 => finSum n (fun j1 => finSum m (fun i2 => finSum n (fun j2 =>
      (p i1 j1 ⊗ (u i1 j1 ⊗ u i1 j1)) ⊗ (p i2 j2 ⊗ (v i2 j2 ⊗ v i2 j2)))))) = Suu ⊗ Svv :=
    hfactor (fun i j => p i j ⊗ (u i j ⊗ u i j)) (fun i j => p i j ⊗ (v i j ⊗ v i j))
  have hP2 : finSum m (fun i1 => finSum n (fun j1 => finSum m (fun i2 => finSum n (fun j2 =>
      (p i2 j2 ⊗ (u i2 j2 ⊗ u i2 j2)) ⊗ (p i1 j1 ⊗ (v i1 j1 ⊗ v i1 j1)))))) = Suu ⊗ Svv := by
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (fun j2 =>
      F.mul_comm (p i2 j2 ⊗ (u i2 j2 ⊗ u i2 j2)) (p i1 j1 ⊗ (v i1 j1 ⊗ v i1 j1))))))]
    rw [hfactor (fun i j => p i j ⊗ (v i j ⊗ v i j)) (fun i j => p i j ⊗ (u i j ⊗ u i j))]
    exact F.mul_comm Svv Suu
  have hCross : finSum m (fun i1 => finSum n (fun j1 => finSum m (fun i2 => finSum n (fun j2 =>
      (p i1 j1 ⊗ (u i1 j1 ⊗ v i1 j1)) ⊗ (p i2 j2 ⊗ (u i2 j2 ⊗ v i2 j2)))))) = Suv ⊗ Suv :=
    hfactor (fun i j => p i j ⊗ (u i j ⊗ v i j)) (fun i j => p i j ⊗ (u i j ⊗ v i j))
  have hD_eq : D = two ⊗ ((Suu ⊗ Svv) ⊟ (Suv ⊗ Suv)) := by
    show finSum m _ = _
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (fun j2 =>
      hterm i1 j1 i2 j2))))]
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
    let A := Suu ⊗ Svv
    let B := Suv ⊗ Suv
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

/-! ### Finite Matrix Primitives -/

abbrev Mat (α : Type) (m n : Nat) := Fin m → Fin n → α

def matMul {m k n : Nat} (A : Mat α m k) (B : Mat α k n) : Mat α m n :=
  fun i j => finSum k (fun r => A i r ⊗ B r j)

def matSq {N : Nat} (X : Mat α N N) : Mat α N N := matMul X X

def matTrace {N : Nat} (A : Mat α N N) : α := finSum N (fun i => A i i)

def isSymm {N : Nat} (X : Mat α N N) : Prop := ∀ i j, X i j = X j i

/-- Weighted Lyapunov quadratic form `Phi_W(H) = sum_{i,k} H_{ik}^2 / (w_i w_k (w_i + w_k))`. -/
def phiW {N : Nat} (w : Fin N → α) (H : Mat α N N) : α :=
  finSum N (fun i => finSum N (fun k =>
    (H i k ⊗ H i k) ⊘ ((w i ⊗ w k) ⊗ (w i ⊞ w k))))

/-- Weighted trace `T_W(X) = Tr(W^{-1} X^2) = sum_i (X^2)_{ii} / w_i`. -/
def traceW {N : Nat} (w : Fin N → α) (X : Mat α N N) : α :=
  finSum N (fun i => (matSq X i i) ⊘ (w i))

/-- Cubic-Lyapunov cross trace `Tr(W^{-1} X^2 W^{-1} X) = sum_{i,k} (X^2)_{ik} X_{ik} / (w_i w_k)`. -/
def crossTraceW {N : Nat} (w : Fin N → α) (X : Mat α N N) : α :=
  finSum N (fun i => finSum N (fun k =>
    ((matSq X i k) ⊗ (X i k)) ⊘ (w i ⊗ w k)))

/-! ### Theorem 1.2: Master Cubic-Lyapunov Trace Inequality (Arbitrary `N`) -/

/-- Exact weighted Lyapunov norm identity: `Phi_W(W X + X W) = 2 * T_W(X)` for symmetric `X`. -/
theorem lyapunov_norm_WX_plus_XW {N : Nat} (w : Fin N → α) (hw : ∀ i, (𝟎 : α) ≺ w i)
    (X : Mat α N N) (hX : isSymm X) :
    phiW w (fun i k => (w i ⊞ w k) ⊗ X i k) = two ⊗ traceW w X := by
  unfold phiW traceW matSq matMul
  have hterm : ∀ i k : Fin N,
      (((w i ⊞ w k) ⊗ X i k) ⊗ ((w i ⊞ w k) ⊗ X i k)) ⊘ ((w i ⊗ w k) ⊗ (w i ⊞ w k)) =
      ((X i k ⊗ X i k) ⊘ w k) ⊞ ((X i k ⊗ X i k) ⊘ w i) := by
    intro i k
    have hwi_ne : w i ≠ (𝟎 : α) := ne_zero_of_pos (hw i)
    have hwk_ne : w k ≠ (𝟎 : α) := ne_zero_of_pos (hw k)
    have hwik_ne : w i ⊞ w k ≠ (𝟎 : α) := ne_zero_of_pos (add_pos (hw i) (hw k))
    have hprod_ne : w i ⊗ w k ≠ (𝟎 : α) := ne_zero_of_pos (F.mul_pos _ _ (hw i) (hw k))
    have hden_ne : (w i ⊗ w k) ⊗ (w i ⊞ w k) ≠ (𝟎 : α) :=
      ne_zero_of_pos (F.mul_pos _ _ (F.mul_pos _ _ (hw i) (hw k)) (add_pos (hw i) (hw k)))
    -- Verify by multiplying both sides by (w_i w_k)(w_i + w_k) != 0
    have hlhs : (((((w i ⊞ w k) ⊗ X i k) ⊗ ((w i ⊞ w k) ⊗ X i k)) ⊘ ((w i ⊗ w k) ⊗ (w i ⊞ w k))) ⊗
        ((w i ⊗ w k) ⊗ (w i ⊞ w k))) =
        ((w i ⊞ w k) ⊗ (w i ⊞ w k)) ⊗ (X i k ⊗ X i k) := by
      rw [div_mul_cancel hden_ne]
      calc ((w i ⊞ w k) ⊗ X i k) ⊗ ((w i ⊞ w k) ⊗ X i k)
          = (((w i ⊞ w k) ⊗ X i k) ⊗ (w i ⊞ w k)) ⊗ X i k := (F.mul_assoc _ _ _).symm
        _ = ((w i ⊞ w k) ⊗ (X i k ⊗ (w i ⊞ w k))) ⊗ X i k := by rw [F.mul_assoc (w i ⊞ w k)]
        _ = ((w i ⊞ w k) ⊗ ((w i ⊞ w k) ⊗ X i k)) ⊗ X i k := by rw [F.mul_comm (X i k)]
        _ = (((w i ⊞ w k) ⊗ (w i ⊞ w k)) ⊗ X i k) ⊗ X i k := by rw [← F.mul_assoc (w i ⊞ w k)]
        _ = ((w i ⊞ w k) ⊗ (w i ⊞ w k)) ⊗ (X i k ⊗ X i k) := F.mul_assoc _ _ _
    have hrhs : ((((X i k ⊗ X i k) ⊘ w k) ⊞ ((X i k ⊗ X i k) ⊘ w i)) ⊗
        ((w i ⊗ w k) ⊗ (w i ⊞ w k))) =
        ((w i ⊞ w k) ⊗ (w i ⊞ w k)) ⊗ (X i k ⊗ X i k) := by
      have hsum : (((X i k ⊗ X i k) ⊘ w k) ⊞ ((X i k ⊗ X i k) ⊘ w i)) ⊗ (w i ⊗ w k) =
          (w i ⊞ w k) ⊗ (X i k ⊗ X i k) := by
        rw [right_distrib]
        have s1 : ((X i k ⊗ X i k) ⊘ w k) ⊗ (w i ⊗ w k) = w i ⊗ (X i k ⊗ X i k) := by
          unfold div
          calc ((X i k ⊗ X i k) ⊗ (invF (w k))) ⊗ (w i ⊗ w k)
              = ((X i k ⊗ X i k) ⊗ (invF (w k))) ⊗ (w k ⊗ w i) := by rw [F.mul_comm (w i) (w k)]
            _ = (((X i k ⊗ X i k) ⊗ (invF (w k))) ⊗ w k) ⊗ w i := (F.mul_assoc _ _ _).symm
            _ = ((X i k ⊗ X i k) ⊗ ((invF (w k)) ⊗ w k)) ⊗ w i := by rw [F.mul_assoc (X i k ⊗ X i k)]
            _ = (X i k ⊗ X i k) ⊗ w i := by rw [inv_mul_cancel (w k) hwk_ne, mul_one]
            _ = w i ⊗ (X i k ⊗ X i k) := F.mul_comm _ _
        have s2 : ((X i k ⊗ X i k) ⊘ w i) ⊗ (w i ⊗ w k) = w k ⊗ (X i k ⊗ X i k) := by
          unfold div
          calc ((X i k ⊗ X i k) ⊗ (invF (w i))) ⊗ (w i ⊗ w k)
              = (((X i k ⊗ X i k) ⊗ (invF (w i))) ⊗ w i) ⊗ w k := (F.mul_assoc _ _ _).symm
            _ = ((X i k ⊗ X i k) ⊗ ((invF (w i)) ⊗ w i)) ⊗ w k := by rw [F.mul_assoc (X i k ⊗ X i k)]
            _ = (X i k ⊗ X i k) ⊗ w k := by rw [inv_mul_cancel (w i) hwi_ne, mul_one]
            _ = w k ⊗ (X i k ⊗ X i k) := F.mul_comm _ _
        rw [s1, s2, ← right_distrib]
      rw [← F.mul_assoc, hsum]
      calc ((w i ⊞ w k) ⊗ (X i k ⊗ X i k)) ⊗ (w i ⊞ w k)
          = (w i ⊞ w k) ⊗ ((X i k ⊗ X i k) ⊗ (w i ⊞ w k)) := F.mul_assoc _ _ _
        _ = (w i ⊞ w k) ⊗ ((w i ⊞ w k) ⊗ (X i k ⊗ X i k)) := by rw [F.mul_comm (X i k ⊗ X i k)]
        _ = ((w i ⊞ w k) ⊗ (w i ⊞ w k)) ⊗ (X i k ⊗ X i k) := (F.mul_assoc _ _ _).symm
    have hcomb := hlhs.trans hrhs.symm
    have hmul := congrArg (fun t => t ⊗ (invF ((w i ⊗ w k) ⊗ (w i ⊞ w k)))) hcomb
    rw [F.mul_assoc _ ((w i ⊗ w k) ⊗ (w i ⊞ w k)), F.mul_inv_cancel _ hden_ne, mul_one,
        F.mul_assoc _ ((w i ⊗ w k) ⊗ (w i ⊞ w k)), F.mul_inv_cancel _ hden_ne, mul_one] at hmul
    exact hmul
  rw [finSum_congr (fun i => finSum_congr (fun k => hterm i k))]
  rw [finSum_congr (fun i => finSum_add N _ _), finSum_add]
  have hA : finSum N (fun i => finSum N (fun k => (X i k ⊗ X i k) ⊘ w i)) =
      finSum N (fun i => (finSum N (fun r => X i r ⊗ X r i)) ⊘ w i) := by
    apply finSum_congr; intro i
    unfold div
    rw [← finSum_mul_right]
    apply finSum_congr; intro k
    rw [hX k i]
  have hB : finSum N (fun i => finSum N (fun k => (X i k ⊗ X i k) ⊘ w k)) =
      finSum N (fun i => (finSum N (fun r => X i r ⊗ X r i)) ⊘ w i) := by
    rw [finSum_comm]
    have hsym : finSum N (fun k => finSum N (fun i => (X i k ⊗ X i k) ⊘ w k)) =
        finSum N (fun k => finSum N (fun i => (X k i ⊗ X k i) ⊘ w k)) :=
      finSum_congr (fun k => finSum_congr (fun i => by rw [hX i k]))
    rw [hsym]
    exact hA
  rw [hB, hA]
  unfold two
  rw [right_distrib, F.one_mul]

/-- Exact weighted Lyapunov inner product identity:
    `<X^2, W X + X W>_{Phi_W} = Tr(W^{-1} X^2 W^{-1} X)`. -/
theorem lyapunov_inner_X2_WX_plus_XW {N : Nat} (w : Fin N → α) (hw : ∀ i, (𝟎 : α) ≺ w i)
    (X : Mat α N N) :
    finSum N (fun i => finSum N (fun k =>
      (invF ((w i ⊗ w k) ⊗ (w i ⊞ w k))) ⊗ ((matSq X i k) ⊗ ((w i ⊞ w k) ⊗ X i k)))) =
    crossTraceW w X := by
  unfold crossTraceW
  apply finSum_congr; intro i
  apply finSum_congr; intro k
  have hprod_ne : w i ⊗ w k ≠ (𝟎 : α) := ne_zero_of_pos (F.mul_pos _ _ (hw i) (hw k))
  have hwik_ne : w i ⊞ w k ≠ (𝟎 : α) := ne_zero_of_pos (add_pos (hw i) (hw k))
  unfold div
  rw [inv_mul_rev (w i ⊗ w k) (w i ⊞ w k) hprod_ne hwik_ne]
  calc ((invF (w i ⊞ w k)) ⊗ (invF (w i ⊗ w k))) ⊗ ((matSq X i k) ⊗ ((w i ⊞ w k) ⊗ X i k))
      = ((invF (w i ⊗ w k)) ⊗ (invF (w i ⊞ w k))) ⊗ ((w i ⊞ w k) ⊗ ((matSq X i k) ⊗ X i k)) := by
        rw [F.mul_comm (invF (w i ⊞ w k)) (invF (w i ⊗ w k))]
        congr 1
        rw [← F.mul_assoc, F.mul_comm (matSq X i k) (w i ⊞ w k), F.mul_assoc]
    _ = (invF (w i ⊗ w k)) ⊗ ((invF (w i ⊞ w k)) ⊗ ((w i ⊞ w k) ⊗ ((matSq X i k) ⊗ X i k))) :=
        F.mul_assoc _ _ _
    _ = (invF (w i ⊗ w k)) ⊗ (((invF (w i ⊞ w k)) ⊗ (w i ⊞ w k)) ⊗ ((matSq X i k) ⊗ X i k)) := by
        rw [← F.mul_assoc (invF (w i ⊞ w k))]
    _ = (invF (w i ⊗ w k)) ⊗ ((matSq X i k) ⊗ X i k) := by
        rw [inv_mul_cancel (w i ⊞ w k) hwik_ne, F.one_mul]
    _ = ((matSq X i k) ⊗ X i k) ⊗ (invF (w i ⊗ w k)) := F.mul_comm _ _

/-- CS1 (Weighted Lyapunov Cauchy-Schwarz, arbitrary `N`):
    `(Tr(W^{-1} X^2 W^{-1} X))^2 <= Phi_W(X^2) * (2 * T_W(X))`. -/
theorem cs1_weighted_lyapunov {N : Nat} (w : Fin N → α) (hw : ∀ i, (𝟎 : α) ≺ w i)
    (X : Mat α N N) (hX : isSymm X) :
    (crossTraceW w X) ⊗ (crossTraceW w X) ≼ phiW w (matSq X) ⊗ (two ⊗ traceW w X) := by
  let p : Fin N → Fin N → α := fun i k => invF ((w i ⊗ w k) ⊗ (w i ⊞ w k))
  let u : Fin N → Fin N → α := fun i k => matSq X i k
  let v : Fin N → Fin N → α := fun i k => (w i ⊞ w k) ⊗ X i k
  have hp : ∀ i k, (𝟎 : α) ≼ p i k := fun i k =>
    le_of_lt (inv_pos_of_pos (F.mul_pos _ _ (F.mul_pos _ _ (hw i) (hw k)) (add_pos (hw i) (hw k))))
  have hcs := weighted_cauchy_schwarz_fin2 N N p u v hp
  have hinner : finSum N (fun i => finSum N (fun k => p i k ⊗ (u i k ⊗ v i k))) = crossTraceW w X :=
    lyapunov_inner_X2_WX_plus_XW w hw X
  have huu : finSum N (fun i => finSum N (fun k => p i k ⊗ (u i k ⊗ u i k))) = phiW w (matSq X) := by
    unfold phiW div
    apply finSum_congr; intro i; apply finSum_congr; intro k
    exact F.mul_comm _ _
  have hvv : finSum N (fun i => finSum N (fun k => p i k ⊗ (v i k ⊗ v i k))) = two ⊗ traceW w X := by
    rw [← lyapunov_norm_WX_plus_XW w hw X hX]
    unfold phiW div
    apply finSum_congr; intro i; apply finSum_congr; intro k
    exact F.mul_comm _ _
  rw [hinner, huu, hvv] at hcs
  exact hcs

/-- CS2 (Hilbert-Schmidt spectral trace inequality, arbitrary `N`):
    For any eigenvalues `lam r >= 0` and symmetric matrix `B` (representing `U^T W^{-1} U`),
    `(sum_r B_{rr} lam_r^2)^2 <= (sum_{r,s} B_{rs}^2 lam_r^2 lam_s) * (sum_r lam_r)`. -/
theorem cs2_spectral_trace_ineq {N : Nat} (lam : Fin N → α) (hlam : ∀ r, (𝟎 : α) ≼ lam r)
    (B : Mat α N N) :
    (finSum N (fun r => B r r ⊗ (lam r ⊗ lam r))) ⊗
      (finSum N (fun r => B r r ⊗ (lam r ⊗ lam r))) ≼
    (finSum N (fun r => finSum N (fun s => (B r s ⊗ B r s) ⊗ ((lam r ⊗ lam r) ⊗ lam s)))) ⊗
      (finSum N lam) := by
  -- Step 1: weighted Cauchy-Schwarz with p_r = lam_r >= 0, u_r = B_{rr} * lam_r, v_r = 1
  have hcs := weighted_cauchy_schwarz_fin N lam (fun r => B r r ⊗ lam r) (fun _ => (𝟏 : α)) hlam
  have hlhs : finSum N (fun r => lam r ⊗ ((B r r ⊗ lam r) ⊗ (𝟏 : α))) =
      finSum N (fun r => B r r ⊗ (lam r ⊗ lam r)) := by
    apply finSum_congr; intro r
    rw [mul_one, ← F.mul_assoc, F.mul_comm (lam r) (B r r), F.mul_assoc]
  have hdiag : finSum N (fun r => lam r ⊗ ((B r r ⊗ lam r) ⊗ (B r r ⊗ lam r))) =
      finSum N (fun r => (B r r ⊗ B r r) ⊗ ((lam r ⊗ lam r) ⊗ lam r)) := by
    apply finSum_congr; intro r
    have h1 : (B r r ⊗ lam r) ⊗ (B r r ⊗ lam r) = (B r r ⊗ B r r) ⊗ (lam r ⊗ lam r) := by
      calc (B r r ⊗ lam r) ⊗ (B r r ⊗ lam r)
          = ((B r r ⊗ lam r) ⊗ B r r) ⊗ lam r := (F.mul_assoc _ _ _).symm
        _ = (B r r ⊗ (lam r ⊗ B r r)) ⊗ lam r := by rw [F.mul_assoc (B r r)]
        _ = (B r r ⊗ (B r r ⊗ lam r)) ⊗ lam r := by rw [F.mul_comm (lam r) (B r r)]
        _ = ((B r r ⊗ B r r) ⊗ lam r) ⊗ lam r := by rw [← F.mul_assoc (B r r)]
        _ = (B r r ⊗ B r r) ⊗ (lam r ⊗ lam r) := F.mul_assoc _ _ _
    rw [h1, F.mul_comm (lam r), F.mul_assoc]
  have hone : finSum N (fun r => lam r ⊗ ((𝟏 : α) ⊗ (𝟏 : α))) = finSum N lam := by
    apply finSum_congr; intro r; rw [mul_one, mul_one]
  rw [hlhs, hdiag, hone] at hcs
  -- Step 2: diagonal part <= full double sum (since every off-diagonal term is >= 0)
  have hdiag_le_full :
      finSum N (fun r => (B r r ⊗ B r r) ⊗ ((lam r ⊗ lam r) ⊗ lam r)) ≼
      finSum N (fun r => finSum N (fun s => (B r s ⊗ B r s) ⊗ ((lam r ⊗ lam r) ⊗ lam s))) := by
    apply finSum_le
    intro r
    have hpick : ∀ (k : Nat) (f : Fin k → α) (hf : ∀ s, (𝟎 : α) ≼ f s) (idx : Fin k),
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
    exact hpick N (fun s => (B r s ⊗ B r s) ⊗ ((lam r ⊗ lam r) ⊗ lam s))
      (fun s => F.mul_nonneg _ _ (sq_nonneg _) (F.mul_nonneg _ _ (sq_nonneg _) (hlam s))) r
  have hS_nonneg : (𝟎 : α) ≼ finSum N lam := finSum_nonneg hlam
  exact F.le_trans _ _ _ hcs (mul_le_mul_of_nonneg_right hdiag_le_full hS_nonneg)

/-- Theorem 1.2 (Master Cubic-Lyapunov Trace Inequality for arbitrary `N`):
    Given positive diagonal weights `w`, symmetric `X`, `T := traceW w X > 0`, `S := matTrace X > 0`,
    and the CS2 Hilbert-Schmidt inequality `T^2 <= crossTraceW w X * S` (certified for any PSD
    spectrally decomposed `X` by `cs2_spectral_trace_ineq`):
    `T - S <= T^3 / (2 S^2) - T / 2 <= Phi_W(X^2) - T / 2`. -/
theorem master_cubic_lyapunov_theorem {N : Nat} (w : Fin N → α) (hw : ∀ i, (𝟎 : α) ≺ w i)
    (X : Mat α N N) (hX : isSymm X)
    (hT_pos : (𝟎 : α) ≺ traceW w X) (hS_pos : (𝟎 : α) ≺ matTrace X)
    (hCS2 : traceW w X ⊗ traceW w X ≼ crossTraceW w X ⊗ matTrace X) :
    (traceW w X ⊟ matTrace X ≼
      ((traceW w X ⊗ traceW w X ⊗ traceW w X) ⊘ (two ⊗ (matTrace X ⊗ matTrace X))) ⊟
        (traceW w X ⊘ two)) ∧
    (((traceW w X ⊗ traceW w X ⊗ traceW w X) ⊘ (two ⊗ (matTrace X ⊗ matTrace X))) ⊟
        (traceW w X ⊘ two) ≼
      phiW w (matSq X) ⊟ (traceW w X ⊘ two)) := by
  let T := traceW w X
  let S := matTrace X
  let C := crossTraceW w X
  let P := phiW w (matSq X)
  refine ⟨cubic_ge_linear (le_of_lt hT_pos) hS_pos, ?_⟩
  -- Need T^3 / (2 S^2) <= P, then subtract T / 2 from both sides
  have hC_nonneg : (𝟎 : α) ≼ C := by
    have hT2_nonneg : (𝟎 : α) ≼ T ⊗ T := sq_nonneg T
    have hCS_nonneg : (𝟎 : α) ≼ C ⊗ S := F.le_trans _ _ _ hT2_nonneg hCS2
    have hinvS := inv_pos_of_pos hS_pos
    have hm := mul_le_mul_of_nonneg_right hCS_nonneg (le_of_lt hinvS)
    rw [zero_mul, F.mul_assoc, F.mul_inv_cancel S (ne_zero_of_pos hS_pos), mul_one] at hm
    exact hm
  have hCS2_sq : (T ⊗ T) ⊗ (T ⊗ T) ≼ (C ⊗ C) ⊗ (S ⊗ S) := by
    have h1 := mul_le_mul_of_nonneg_left hCS2 (sq_nonneg T)
    have h2 := mul_le_mul_of_nonneg_right hCS2 (F.mul_nonneg _ _ hC_nonneg (le_of_lt hS_pos))
    have h3 := F.le_trans _ _ _ h1 h2
    have hrearr : (C ⊗ S) ⊗ (C ⊗ S) = (C ⊗ C) ⊗ (S ⊗ S) := by
      calc (C ⊗ S) ⊗ (C ⊗ S) = ((C ⊗ S) ⊗ C) ⊗ S := (F.mul_assoc _ _ _).symm
        _ = (C ⊗ (S ⊗ C)) ⊗ S := by rw [F.mul_assoc C S C]
        _ = (C ⊗ (C ⊗ S)) ⊗ S := by rw [F.mul_comm S C]
        _ = ((C ⊗ C) ⊗ S) ⊗ S := by rw [← F.mul_assoc C C S]
        _ = (C ⊗ C) ⊗ (S ⊗ S) := F.mul_assoc _ _ _
    rw [hrearr] at h3
    exact h3
  have hCS1 : C ⊗ C ≼ P ⊗ (two ⊗ T) := cs1_weighted_lyapunov w hw X hX
  have hchain : (T ⊗ T) ⊗ (T ⊗ T) ≼ (P ⊗ (two ⊗ T)) ⊗ (S ⊗ S) :=
    F.le_trans _ _ _ hCS2_sq (mul_le_mul_of_nonneg_right hCS1 (sq_nonneg S))
  -- Cancel one factor of T > 0: T^3 <= P * (2 S^2)
  have hT3_le : (T ⊗ T ⊗ T) ≼ P ⊗ (two ⊗ (S ⊗ S)) := by
    have hL : (T ⊗ T) ⊗ (T ⊗ T) = (T ⊗ T ⊗ T) ⊗ T := (F.mul_assoc (T ⊗ T) T T).symm
    have hR : (P ⊗ (two ⊗ T)) ⊗ (S ⊗ S) = (P ⊗ (two ⊗ (S ⊗ S))) ⊗ T := by
      calc (P ⊗ (two ⊗ T)) ⊗ (S ⊗ S)
          = (P ⊗ (T ⊗ two)) ⊗ (S ⊗ S) := by rw [F.mul_comm two T]
        _ = ((P ⊗ T) ⊗ two) ⊗ (S ⊗ S) := by rw [← F.mul_assoc P T two]
        _ = (P ⊗ T) ⊗ (two ⊗ (S ⊗ S)) := F.mul_assoc _ _ _
        _ = (T ⊗ P) ⊗ (two ⊗ (S ⊗ S)) := by rw [F.mul_comm P T]
        _ = T ⊗ (P ⊗ (two ⊗ (S ⊗ S))) := F.mul_assoc _ _ _
        _ = (P ⊗ (two ⊗ (S ⊗ S))) ⊗ T := F.mul_comm _ _
    rw [hL, hR] at hchain
    have hm : ((T ⊗ T ⊗ T) ⊗ T) ⊗ (invF T) ≼ ((P ⊗ (two ⊗ (S ⊗ S))) ⊗ T) ⊗ (invF T) :=
      mul_le_mul_of_nonneg_right hchain (le_of_lt (inv_pos_of_pos hT_pos))
    rw [F.mul_assoc (T ⊗ T ⊗ T) T (invF T), F.mul_inv_cancel T (ne_zero_of_pos hT_pos), mul_one,
        F.mul_assoc (P ⊗ (two ⊗ (S ⊗ S))) T (invF T), F.mul_inv_cancel T (ne_zero_of_pos hT_pos),
        mul_one] at hm
    exact hm
  have h2S2_pos : (𝟎 : α) ≺ two ⊗ (S ⊗ S) := F.mul_pos _ _ two_pos (F.mul_pos _ _ hS_pos hS_pos)
  have hdiv : (T ⊗ T ⊗ T) ⊘ (two ⊗ (S ⊗ S)) ≼ P := (div_le_iff_le_mul h2S2_pos).mpr hT3_le
  exact add_le_add_right (⊖ (T ⊘ two)) hdiv

/-! ### Theorem 1.3 / Lemma 4.1 Binary Bridge: Harmonic Parseval Inequality (Arbitrary `na, nb`) -/

/-- Binary Harmonic Parseval Inequality (arbitrary spectral dimensions `na, nb`):
    Given positive eigenvalues `a i > 0`, `b k > 0`, nonnegative terms `g i k <= x i k + y i k`
    with row/column Parseval bounds `sum_k x_{ik}^2 <= p_i` and `sum_i y_{ik}^2 <= q_k`:
    `sum_{i,k} (2 a_i b_k / (a_i + b_k)) g_{ik}^2 <= 2 sum_i a_i p_i + 2 sum_k b_k q_k`. -/
theorem binary_harmonic_parseval_theorem {na nb : Nat}
    (a : Fin na → α) (b : Fin nb → α)
    (ha : ∀ i, (𝟎 : α) ≺ a i) (hb : ∀ k, (𝟎 : α) ≺ b k)
    (g x y : Fin na → Fin nb → α)
    (hg_nonneg : ∀ i k, (𝟎 : α) ≼ g i k)
    (hg_le : ∀ i k, g i k ≼ x i k ⊞ y i k)
    (p : Fin na → α) (q : Fin nb → α)
    (hp : ∀ i, finSum nb (fun k => x i k ⊗ x i k) ≼ p i)
    (hq : ∀ k, finSum na (fun i => y i k ⊗ y i k) ≼ q k) :
    finSum na (fun i => finSum nb (fun k =>
      ((two ⊗ (a i ⊗ b k)) ⊘ (a i ⊞ b k)) ⊗ (g i k ⊗ g i k))) ≼
    (two ⊗ finSum na (fun i => a i ⊗ p i)) ⊞ (two ⊗ finSum nb (fun k => b k ⊗ q k)) := by
  -- Step 1: g_{ik}^2 <= (x_{ik} + y_{ik})^2 and apply harmonic_parseval_scalar entrywise
  have hstep1 :
      finSum na (fun i => finSum nb (fun k =>
        ((two ⊗ (a i ⊗ b k)) ⊘ (a i ⊞ b k)) ⊗ (g i k ⊗ g i k))) ≼
      finSum na (fun i => finSum nb (fun k =>
        (two ⊗ (a i ⊗ (x i k ⊗ x i k))) ⊞ (two ⊗ (b k ⊗ (y i k ⊗ y i k))))) := by
    apply finSum_le; intro i; apply finSum_le; intro k
    have hcoeff_pos : (𝟎 : α) ≺ (two ⊗ (a i ⊗ b k)) ⊘ (a i ⊞ b k) := by
      unfold div
      exact F.mul_pos _ _ (F.mul_pos _ _ two_pos (F.mul_pos _ _ (ha i) (hb k)))
        (inv_pos_of_pos (add_pos (ha i) (hb k)))
    have hxy_nonneg : (𝟎 : α) ≼ x i k ⊞ y i k := F.le_trans _ _ _ (hg_nonneg i k) (hg_le i k)
    have hgsq : g i k ⊗ g i k ≼ (x i k ⊞ y i k) ⊗ (x i k ⊞ y i k) :=
      F.le_trans _ (g i k ⊗ (x i k ⊞ y i k)) _
        (mul_le_mul_of_nonneg_left (hg_le i k) (hg_nonneg i k))
        (mul_le_mul_of_nonneg_right (hg_le i k) hxy_nonneg)
    exact F.le_trans _ _ _
      (mul_le_mul_of_nonneg_left hgsq (le_of_lt hcoeff_pos))
      (harmonic_parseval_scalar (ha i) (hb k) (x i k) (y i k))
  -- Step 2: split sum and apply Parseval bounds hp, hq
  have hsplit :
      finSum na (fun i => finSum nb (fun k =>
        (two ⊗ (a i ⊗ (x i k ⊗ x i k))) ⊞ (two ⊗ (b k ⊗ (y i k ⊗ y i k))))) =
      (two ⊗ finSum na (fun i => a i ⊗ finSum nb (fun k => x i k ⊗ x i k))) ⊞
      (two ⊗ finSum nb (fun k => b k ⊗ finSum na (fun i => y i k ⊗ y i k))) := by
    rw [finSum_congr (fun i => finSum_add nb _ _), finSum_add]
    congr 1
    · rw [finSum_congr (fun i => finSum_mul_left nb two _), finSum_mul_left]
      congr 1; apply finSum_congr; intro i
      exact finSum_mul_left nb (a i) (fun k => x i k ⊗ x i k)
    · rw [finSum_comm]
      rw [finSum_congr (fun k => finSum_mul_left na two _), finSum_mul_left]
      congr 1; apply finSum_congr; intro k
      exact finSum_mul_left na (b k) (fun i => y i k ⊗ y i k)
  rw [hsplit] at hstep1
  have hA : two ⊗ finSum na (fun i => a i ⊗ finSum nb (fun k => x i k ⊗ x i k)) ≼
      two ⊗ finSum na (fun i => a i ⊗ p i) :=
    mul_le_mul_of_nonneg_left
      (finSum_le (fun i => mul_le_mul_of_nonneg_left (hp i) (le_of_lt (ha i))))
      (le_of_lt two_pos)
  have hB : two ⊗ finSum nb (fun k => b k ⊗ finSum na (fun i => y i k ⊗ y i k)) ≼
      two ⊗ finSum nb (fun k => b k ⊗ q k) :=
    mul_le_mul_of_nonneg_left
      (finSum_le (fun k => mul_le_mul_of_nonneg_left (hq k) (le_of_lt (hb k))))
      (le_of_lt two_pos)
  exact F.le_trans _ _ _ hstep1 (add_le_add hA hB)

/-! ### Theorem 1.4 Binary Bridge: Block-Lyapunov Contraction Bound (Arbitrary `na, nb`) -/

/-- Exact Lyapunov trace identity for any symmetric matrix `X` with `(X^2)_{ii} = w_i^2`:
    `2 * sum_{i,j} (X_{ij} - w_i delta_{ij})^2 / w_i = 4 * (sum_i w_i - Tr(X))`. -/
theorem lyapunov_trace_identity {N : Nat} (w : Fin N → α) (hw : ∀ i, (𝟎 : α) ≺ w i)
    (X : Mat α N N) (hX : isSymm X) (hdiag : ∀ i, matSq X i i = w i ⊗ w i) :
    two ⊗ finSum N (fun i =>
      (((X i i ⊟ w i) ⊗ (X i i ⊟ w i)) ⊞
        finSum N (fun j => if j = i then (𝟎 : α) else X i j ⊗ X i j)) ⊘ w i) =
    four ⊗ (finSum N w ⊟ matTrace X) := by
  have hrow : ∀ i : Fin N,
      (((X i i ⊟ w i) ⊗ (X i i ⊟ w i)) ⊞
        finSum N (fun j => if j = i then (𝟎 : α) else X i j ⊗ X i j)) ⊘ w i =
      two ⊗ (w i ⊟ X i i) := by
    intro i
    have hwi_ne : w i ≠ (𝟎 : α) := ne_zero_of_pos (hw i)
    -- Step A: (X_ii)^2 + sum_{j != i} X_ij^2 = (X^2)_ii = w_i^2
    have hdecomp : ∀ (k : Nat) (f : Fin k → α) (idx : Fin k),
        finSum k f = f idx ⊞ finSum k (fun j => if j = idx then (𝟎 : α) else f j) := by
      intro k
      induction k with
      | zero => intro _ idx; exact Fin.elim0 idx
      | succ k ih =>
        intro f idx
        unfold finSum
        have hcast_ne : ∀ j : Fin k, j.castSucc ≠ Fin.last k := fun j h =>
          Nat.ne_of_lt j.isLt (congrArg Fin.val h)
        cases idx using Fin.lastCases with
        | last =>
          have hcongr : finSum k (fun j => if j.castSucc = Fin.last k then (𝟎 : α) else f j.castSucc) =
              finSum k (fun j => f j.castSucc) :=
            finSum_congr (fun j => by simp [hcast_ne j])
          simp only [↓reduceIte]
          rw [hcongr, add_zero, F.add_comm]
        | cast j =>
          have hne : Fin.last k ≠ j.castSucc := (hcast_ne j).symm
          simp only [hne, ↓reduceIte]
          have hcongr : finSum k (fun r => if r.castSucc = j.castSucc then (𝟎 : α) else f r.castSucc) =
              finSum k (fun r => if r = j then (𝟎 : α) else f r.castSucc) := by
            apply finSum_congr; intro r
            have hiff : (r.castSucc = j.castSucc) ↔ (r = j) :=
              ⟨Fin.castSucc_inj.mp, congrArg Fin.castSucc⟩
            by_cases hrj : r = j
            · simp [hrj]
            · simp [hrj, hiff]
          rw [hcongr, ih (fun r => f r.castSucc) j, F.add_assoc]
    have hrow_sq : (X i i ⊗ X i i) ⊞ finSum N (fun j => if j = i then (𝟎 : α) else X i j ⊗ X i j) =
        w i ⊗ w i := by
      have h1 : finSum N (fun j => X i j ⊗ X i j) = matSq X i i := by
        unfold matSq matMul
        apply finSum_congr; intro j; rw [hX j i]
      rw [← hdecomp N (fun j => X i j ⊗ X i j) i, h1, hdiag i]
    -- Step B: (X_ii - w_i)^2 + R = (X_ii^2 + R) + w_i^2 - 2 w_i X_ii = 2 w_i (w_i - X_ii)
    have hnum : ((X i i ⊟ w i) ⊗ (X i i ⊟ w i)) ⊞
        finSum N (fun j => if j = i then (𝟎 : α) else X i j ⊗ X i j) =
        (two ⊗ (w i ⊟ X i i)) ⊗ w i := by
      have hsq : (X i i ⊟ w i) ⊗ (X i i ⊟ w i) =
          ((X i i ⊗ X i i) ⊞ (w i ⊗ w i)) ⊟ (two ⊗ (X i i ⊗ w i)) := by
        rw [sub_mul, mul_sub, mul_sub, F.mul_comm (w i) (X i i)]
        unfold two; rw [right_distrib, F.one_mul]
        let x := X i i ⊗ X i i; let y := X i i ⊗ w i; let z := w i ⊗ w i
        show (x ⊟ y) ⊟ (y ⊟ z) = (x ⊞ z) ⊟ (y ⊞ y)
        unfold sub; rw [neg_add, neg_add, neg_neg]
        calc (x ⊞ (⊖ y)) ⊞ ((⊖ y) ⊞ z)
            = ((x ⊞ (⊖ y)) ⊞ (⊖ y)) ⊞ z := (F.add_assoc _ _ _).symm
          _ = (x ⊞ ((⊖ y) ⊞ (⊖ y))) ⊞ z := by rw [F.add_assoc x (⊖ y) (⊖ y)]
          _ = x ⊞ (((⊖ y) ⊞ (⊖ y)) ⊞ z) := F.add_assoc _ _ _
          _ = x ⊞ (z ⊞ ((⊖ y) ⊞ (⊖ y))) := by rw [F.add_comm _ z]
          _ = (x ⊞ z) ⊞ ((⊖ y) ⊞ (⊖ y)) := (F.add_assoc _ _ _).symm
      rw [hsq]
      let R := finSum N (fun j => if j = i then (𝟎 : α) else X i j ⊗ X i j)
      let x := X i i ⊗ X i i
      let ww := w i ⊗ w i
      let M := two ⊗ (X i i ⊗ w i)
      have hRx : x ⊞ R = ww := hrow_sq
      show ((x ⊞ ww) ⊟ M) ⊞ R = (two ⊗ (w i ⊟ X i i)) ⊗ w i
      have hre : ((x ⊞ ww) ⊟ M) ⊞ R = (ww ⊞ ww) ⊟ M := by
        unfold sub
        calc ((x ⊞ ww) ⊞ (⊖ M)) ⊞ R
            = (x ⊞ ww) ⊞ ((⊖ M) ⊞ R) := F.add_assoc _ _ _
          _ = (x ⊞ ww) ⊞ (R ⊞ (⊖ M)) := by rw [F.add_comm (⊖ M) R]
          _ = ((x ⊞ ww) ⊞ R) ⊞ (⊖ M) := (F.add_assoc _ _ _).symm
          _ = ((ww ⊞ x) ⊞ R) ⊞ (⊖ M) := by rw [F.add_comm x ww]
          _ = (ww ⊞ (x ⊞ R)) ⊞ (⊖ M) := by rw [F.add_assoc ww x R]
          _ = (ww ⊞ ww) ⊞ (⊖ M) := by rw [hRx]
      rw [hre]
      -- Show (ww + ww) - 2 (X_ii * w_i) = (2 * (w_i - X_ii)) * w_i
      rw [F.mul_assoc two (w i ⊟ X i i) (w i), sub_mul, mul_sub]
      unfold two
      rw [right_distrib, F.one_mul]
      rfl
    rw [hnum, mul_div_cancel hwi_ne]
  rw [finSum_congr hrow]
  rw [finSum_mul_left, finSum_sub N w (fun i => X i i)]
  unfold matTrace four
  rw [← F.mul_assoc]
  congr 1
  unfold two
  rw [right_distrib, F.one_mul]

/-- Bipartite Lyapunov off-diagonal bound (Theorem 1.4, Step 3, arbitrary `na, nb`):
    Given diagonal weights `a : Fin na -> α`, `b : Fin nb -> α` positive, symmetric diagonal
    blocks `XA`, `XB`, and off-diagonal block `C : Mat α na nb` satisfying the diagonal
    squares identities `(XA^2 + C C^T)_{ii} = a_i^2` and `(XB^2 + C^T C)_{kk} = b_k^2`:
    `2 sum_{i,k} (C_{ik}^2 / a_i + C_{ik}^2 / b_k) <= 4 (sum_i a_i + sum_k b_k - Tr(XA) - Tr(XB))`. -/
theorem bipartite_lyapunov_offdiag_bound {na nb : Nat}
    (a : Fin na → α) (b : Fin nb → α)
    (ha : ∀ i, (𝟎 : α) ≺ a i) (hb : ∀ k, (𝟎 : α) ≺ b k)
    (XA : Mat α na na) (XB : Mat α nb nb) (C : Mat α na nb)
    (hXA : isSymm XA) (hXB : isSymm XB)
    (hdiagA : ∀ i, matSq XA i i ⊞ finSum nb (fun k => C i k ⊗ C i k) = a i ⊗ a i)
    (hdiagB : ∀ k, matSq XB k k ⊞ finSum na (fun i => C i k ⊗ C i k) = b k ⊗ b k) :
    two ⊗ (finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ a i)) ⊞
           finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ b k))) ≼
    four ⊗ ((finSum na a ⊞ finSum nb b) ⊟ (matTrace XA ⊞ matTrace XB)) := by
  -- Rowwise A-block identity: (XA_ii - a_i)^2 + sum_{r!=i} XA_ir^2 + sum_k C_ik^2 = 2 a_i (a_i - XA_ii)
  have hrowA : ∀ i : Fin na,
      (finSum nb (fun k => C i k ⊗ C i k)) ⊘ a i ≼ two ⊗ (a i ⊟ XA i i) := by
    intro i
    have hai_ne : a i ≠ (𝟎 : α) := ne_zero_of_pos (ha i)
    have hsqA : (XA i i ⊗ XA i i) ≼ matSq XA i i := by
      unfold matSq matMul
      have hpick : ∀ (k : Nat) (f : Fin k → α) (hf : ∀ r, (𝟎 : α) ≼ f r) (idx : Fin k),
          f idx ≼ finSum k f := by
        intro k
        induction k with
        | zero => intro _ _ idx; exact Fin.elim0 idx
        | succ k ih =>
          intro f hf idx
          unfold finSum
          cases idx using Fin.lastCases with
          | last =>
            have h0 : (𝟎 : α) ≼ finSum k (fun r => f r.castSucc) :=
              finSum_nonneg (fun r => hf r.castSucc)
            have h1 := add_le_add_right (f (Fin.last k)) h0
            rw [F.zero_add] at h1; exact h1
          | cast j =>
            have h1 := ih (fun r => f r.castSucc) (fun r => hf r.castSucc) j
            have h2 := add_le_add h1 (hf (Fin.last k))
            rw [add_zero] at h2; exact h2
      have hcongr : finSum na (fun r => XA i r ⊗ XA r i) = finSum na (fun r => XA i r ⊗ XA i r) :=
        finSum_congr (fun r => by rw [hXA r i])
      rw [hcongr]
      exact hpick na (fun r => XA i r ⊗ XA i r) (fun r => sq_nonneg _) i
    -- (XA_ii - a_i)^2 >= 0 => 2 a_i XA_ii - a_i^2 <= XA_ii^2 <= (XA^2)_ii
    -- Adding sum_k C_ik^2: 2 a_i XA_ii - a_i^2 + sum_k C_ik^2 <= a_i^2
    -- => sum_k C_ik^2 <= 2 a_i (a_i - XA_ii)!
    have hsq_nonneg : (𝟎 : α) ≼ (XA i i ⊟ a i) ⊗ (XA i i ⊟ a i) := sq_nonneg _
    have hdiff_id : (XA i i ⊟ a i) ⊗ (XA i i ⊟ a i) =
        ((XA i i ⊗ XA i i) ⊞ (a i ⊗ a i)) ⊟ (two ⊗ (XA i i ⊗ a i)) := by
      rw [sub_mul, mul_sub, mul_sub, F.mul_comm (a i) (XA i i)]
      unfold two; rw [right_distrib, F.one_mul]
      let x := XA i i ⊗ XA i i; let y := XA i i ⊗ a i; let z := a i ⊗ a i
      show (x ⊟ y) ⊟ (y ⊟ z) = (x ⊞ z) ⊟ (y ⊞ y)
      unfold sub; rw [neg_add, neg_add, neg_neg]
      calc (x ⊞ (⊖ y)) ⊞ ((⊖ y) ⊞ z)
          = ((x ⊞ (⊖ y)) ⊞ (⊖ y)) ⊞ z := (F.add_assoc _ _ _).symm
        _ = (x ⊞ ((⊖ y) ⊞ (⊖ y))) ⊞ z := by rw [F.add_assoc x (⊖ y) (⊖ y)]
        _ = x ⊞ (((⊖ y) ⊞ (⊖ y)) ⊞ z) := F.add_assoc _ _ _
        _ = x ⊞ (z ⊞ ((⊖ y) ⊞ (⊖ y))) := by rw [F.add_comm _ z]
        _ = (x ⊞ z) ⊞ ((⊖ y) ⊞ (⊖ y)) := (F.add_assoc _ _ _).symm
    rw [hdiff_id] at hsq_nonneg
    have h1 : two ⊗ (XA i i ⊗ a i) ≼ (XA i i ⊗ XA i i) ⊞ (a i ⊗ a i) := le_of_sub_nonneg hsq_nonneg
    have h2 : two ⊗ (XA i i ⊗ a i) ≼ matSq XA i i ⊞ (a i ⊗ a i) :=
      F.le_trans _ _ _ h1 (add_le_add_right (a i ⊗ a i) hsqA)
    let Csum := finSum nb (fun k => C i k ⊗ C i k)
    have h3 : (two ⊗ (XA i i ⊗ a i)) ⊞ Csum ≼ (matSq XA i i ⊞ (a i ⊗ a i)) ⊞ Csum :=
      add_le_add_right Csum h2
    have hR : (matSq XA i i ⊞ (a i ⊗ a i)) ⊞ Csum = two ⊗ (a i ⊗ a i) := by
      calc (matSq XA i i ⊞ (a i ⊗ a i)) ⊞ Csum
          = matSq XA i i ⊞ ((a i ⊗ a i) ⊞ Csum) := F.add_assoc _ _ _
        _ = matSq XA i i ⊞ (Csum ⊞ (a i ⊗ a i)) := by rw [F.add_comm (a i ⊗ a i) Csum]
        _ = (matSq XA i i ⊞ Csum) ⊞ (a i ⊗ a i) := (F.add_assoc _ _ _).symm
        _ = (a i ⊗ a i) ⊞ (a i ⊗ a i) := by rw [hdiagA i]
        _ = two ⊗ (a i ⊗ a i) := by unfold two; rw [right_distrib, F.one_mul]
    rw [hR] at h3
    have h4 : Csum ≼ (two ⊗ (a i ⊟ XA i i)) ⊗ a i := by
      have hsub := add_le_add_right (⊖ (two ⊗ (XA i i ⊗ a i))) h3
      have hL : ((two ⊗ (XA i i ⊗ a i)) ⊞ Csum) ⊞ (⊖ (two ⊗ (XA i i ⊗ a i))) = Csum := by
        rw [F.add_comm (two ⊗ (XA i i ⊗ a i)) Csum, F.add_assoc, add_right_neg, add_zero]
      have hR2 : (two ⊗ (a i ⊗ a i)) ⊞ (⊖ (two ⊗ (XA i i ⊗ a i))) =
          (two ⊗ (a i ⊟ XA i i)) ⊗ a i := by
        rw [F.mul_assoc two (a i ⊟ XA i i) (a i), sub_mul, mul_sub]
        rfl
      rw [hL, hR2] at hsub
      exact hsub
    exact (div_le_iff_le_mul (ha i)).mpr h4
  -- Symmetric B-block bound
  have hrowB : ∀ k : Fin nb,
      (finSum na (fun i => C i k ⊗ C i k)) ⊘ b k ≼ two ⊗ (b k ⊟ XB k k) := by
    intro k
    have hsqB : (XB k k ⊗ XB k k) ≼ matSq XB k k := by
      unfold matSq matMul
      have hpick : ∀ (m : Nat) (f : Fin m → α) (hf : ∀ r, (𝟎 : α) ≼ f r) (idx : Fin m),
          f idx ≼ finSum m f := by
        intro m
        induction m with
        | zero => intro _ _ idx; exact Fin.elim0 idx
        | succ m ih =>
          intro f hf idx
          unfold finSum
          cases idx using Fin.lastCases with
          | last =>
            have h0 : (𝟎 : α) ≼ finSum m (fun r => f r.castSucc) :=
              finSum_nonneg (fun r => hf r.castSucc)
            have h1 := add_le_add_right (f (Fin.last m)) h0
            rw [F.zero_add] at h1; exact h1
          | cast j =>
            have h1 := ih (fun r => f r.castSucc) (fun r => hf r.castSucc) j
            have h2 := add_le_add h1 (hf (Fin.last m))
            rw [add_zero] at h2; exact h2
      have hcongr : finSum nb (fun r => XB k r ⊗ XB r k) = finSum nb (fun r => XB k r ⊗ XB k r) :=
        finSum_congr (fun r => by rw [hXB r k])
      rw [hcongr]
      exact hpick nb (fun r => XB k r ⊗ XB k r) (fun r => sq_nonneg _) k
    have hsq_nonneg : (𝟎 : α) ≼ (XB k k ⊟ b k) ⊗ (XB k k ⊟ b k) := sq_nonneg _
    have hdiff_id : (XB k k ⊟ b k) ⊗ (XB k k ⊟ b k) =
        ((XB k k ⊗ XB k k) ⊞ (b k ⊗ b k)) ⊟ (two ⊗ (XB k k ⊗ b k)) := by
      rw [sub_mul, mul_sub, mul_sub, F.mul_comm (b k) (XB k k)]
      unfold two; rw [right_distrib, F.one_mul]
      let x := XB k k ⊗ XB k k; let y := XB k k ⊗ b k; let z := b k ⊗ b k
      show (x ⊟ y) ⊟ (y ⊟ z) = (x ⊞ z) ⊟ (y ⊞ y)
      unfold sub; rw [neg_add, neg_add, neg_neg]
      calc (x ⊞ (⊖ y)) ⊞ ((⊖ y) ⊞ z)
          = ((x ⊞ (⊖ y)) ⊞ (⊖ y)) ⊞ z := (F.add_assoc _ _ _).symm
        _ = (x ⊞ ((⊖ y) ⊞ (⊖ y))) ⊞ z := by rw [F.add_assoc x (⊖ y) (⊖ y)]
        _ = x ⊞ (((⊖ y) ⊞ (⊖ y)) ⊞ z) := F.add_assoc _ _ _
        _ = x ⊞ (z ⊞ ((⊖ y) ⊞ (⊖ y))) := by rw [F.add_comm _ z]
        _ = (x ⊞ z) ⊞ ((⊖ y) ⊞ (⊖ y)) := (F.add_assoc _ _ _).symm
    rw [hdiff_id] at hsq_nonneg
    have h1 : two ⊗ (XB k k ⊗ b k) ≼ (XB k k ⊗ XB k k) ⊞ (b k ⊗ b k) := le_of_sub_nonneg hsq_nonneg
    have h2 : two ⊗ (XB k k ⊗ b k) ≼ matSq XB k k ⊞ (b k ⊗ b k) :=
      F.le_trans _ _ _ h1 (add_le_add_right (b k ⊗ b k) hsqB)
    let Csum := finSum na (fun i => C i k ⊗ C i k)
    have h3 : (two ⊗ (XB k k ⊗ b k)) ⊞ Csum ≼ (matSq XB k k ⊞ (b k ⊗ b k)) ⊞ Csum :=
      add_le_add_right Csum h2
    have hR : (matSq XB k k ⊞ (b k ⊗ b k)) ⊞ Csum = two ⊗ (b k ⊗ b k) := by
      calc (matSq XB k k ⊞ (b k ⊗ b k)) ⊞ Csum
          = matSq XB k k ⊞ ((b k ⊗ b k) ⊞ Csum) := F.add_assoc _ _ _
        _ = matSq XB k k ⊞ (Csum ⊞ (b k ⊗ b k)) := by rw [F.add_comm (b k ⊗ b k) Csum]
        _ = (matSq XB k k ⊞ Csum) ⊞ (b k ⊗ b k) := (F.add_assoc _ _ _).symm
        _ = (b k ⊗ b k) ⊞ (b k ⊗ b k) := by rw [hdiagB k]
        _ = two ⊗ (b k ⊗ b k) := by unfold two; rw [right_distrib, F.one_mul]
    rw [hR] at h3
    have h4 : Csum ≼ (two ⊗ (b k ⊟ XB k k)) ⊗ b k := by
      have hsub := add_le_add_right (⊖ (two ⊗ (XB k k ⊗ b k))) h3
      have hL : ((two ⊗ (XB k k ⊗ b k)) ⊞ Csum) ⊞ (⊖ (two ⊗ (XB k k ⊗ b k))) = Csum := by
        rw [F.add_comm (two ⊗ (XB k k ⊗ b k)) Csum, F.add_assoc, add_right_neg, add_zero]
      have hR2 : (two ⊗ (b k ⊗ b k)) ⊞ (⊖ (two ⊗ (XB k k ⊗ b k))) =
          (two ⊗ (b k ⊟ XB k k)) ⊗ b k := by
        rw [F.mul_assoc two (b k ⊟ XB k k) (b k), sub_mul, mul_sub]
        rfl
      rw [hL, hR2] at hsub
      exact hsub
    exact (div_le_iff_le_mul (hb k)).mpr h4
  -- Sum over i and k and multiply by 2
  have hsumA : finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ a i)) ≼
      two ⊗ (finSum na a ⊟ matTrace XA) := by
    have hrew : finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ a i)) =
        finSum na (fun i => (finSum nb (fun k => C i k ⊗ C i k)) ⊘ a i) :=
      finSum_congr (fun i => by unfold div; rw [← finSum_mul_right])
    rw [hrew]
    have hle := finSum_le hrowA
    rw [finSum_mul_left, finSum_sub na a (fun i => XA i i)] at hle
    exact hle
  have hsumB : finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ b k)) ≼
      two ⊗ (finSum nb b ⊟ matTrace XB) := by
    rw [finSum_comm]
    have hrew : finSum nb (fun k => finSum na (fun i => (C i k ⊗ C i k) ⊘ b k)) =
        finSum nb (fun k => (finSum na (fun i => C i k ⊗ C i k)) ⊘ b k) :=
      finSum_congr (fun k => by unfold div; rw [← finSum_mul_right])
    rw [hrew]
    have hle := finSum_le hrowB
    rw [finSum_mul_left, finSum_sub nb b (fun k => XB k k)] at hle
    exact hle
  have htot := mul_le_mul_of_nonneg_left (add_le_add hsumA hsumB) (le_of_lt two_pos)
  have hrhs_eq :
      two ⊗ ((two ⊗ (finSum na a ⊟ matTrace XA)) ⊞ (two ⊗ (finSum nb b ⊟ matTrace XB))) =
      four ⊗ ((finSum na a ⊞ finSum nb b) ⊟ (matTrace XA ⊞ matTrace XB)) := by
    rw [← F.left_distrib two, ← F.mul_assoc]
    have h22 : two ⊗ two = (four : α) := by
      unfold four two; rw [right_distrib, F.one_mul]
    rw [h22]
    congr 1
    let A := finSum na a; let B := finSum nb b; let X1 := matTrace XA; let X2 := matTrace XB
    show (A ⊟ X1) ⊞ (B ⊟ X2) = (A ⊞ B) ⊟ (X1 ⊞ X2)
    unfold sub; rw [neg_add]
    calc (A ⊞ (⊖ X1)) ⊞ (B ⊞ (⊖ X2))
        = A ⊞ ((⊖ X1) ⊞ (B ⊞ (⊖ X2))) := F.add_assoc _ _ _
      _ = A ⊞ (((⊖ X1) ⊞ B) ⊞ (⊖ X2)) := by rw [← F.add_assoc (⊖ X1) B (⊖ X2)]
      _ = A ⊞ ((B ⊞ (⊖ X1)) ⊞ (⊖ X2)) := by rw [F.add_comm (⊖ X1) B]
      _ = A ⊞ (B ⊞ ((⊖ X1) ⊞ (⊖ X2))) := by rw [F.add_assoc B (⊖ X1) (⊖ X2)]
      _ = (A ⊞ B) ⊞ ((⊖ X1) ⊞ (⊖ X2)) := (F.add_assoc _ _ _).symm
  rw [hrhs_eq] at htot
  exact htot

/-- Theorem 1.4 (Binary Block-Lyapunov Contraction Bound, arbitrary `na, nb`):
    Given positive spectral weights `a`, `b`, symmetric blocks `XA`, `XB`, off-diagonal `C`,
    coupling `E = XA C + C XB`, diagonal square identities `(XA^2 + C C^T)_{ii} = a_i^2`,
    `(XB^2 + C^T C)_{kk} = b_k^2`, and the contraction bounds
    `sum_i (XA C)_{ik}^2 / a_i^2 <= sum_r C_{rk}^2` (from `XA W_A^{-2} XA <= I_A`) and
    `sum_k (C XB)_{ik}^2 / b_k^2 <= sum_s C_{is}^2` (from `XB W_B^{-2} XB <= I_B`):
    `sum_{i,k} 2 E_{ik}^2 / (a_i b_k (a_i + b_k)) <= 4 (sum_i a_i + sum_k b_k - Tr(XA) - Tr(XB))`. -/
theorem binary_block_lyapunov_theorem {na nb : Nat}
    (a : Fin na → α) (b : Fin nb → α)
    (ha : ∀ i, (𝟎 : α) ≺ a i) (hb : ∀ k, (𝟎 : α) ≺ b k)
    (XA : Mat α na na) (XB : Mat α nb nb) (C : Mat α na nb)
    (hXA : isSymm XA) (hXB : isSymm XB)
    (hdiagA : ∀ i, matSq XA i i ⊞ finSum nb (fun k => C i k ⊗ C i k) = a i ⊗ a i)
    (hdiagB : ∀ k, matSq XB k k ⊞ finSum na (fun i => C i k ⊗ C i k) = b k ⊗ b k)
    (hcontrA : ∀ k, finSum na (fun i => (matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i)) ≼
                    finSum na (fun i => C i k ⊗ C i k))
    (hcontrB : ∀ i, finSum nb (fun k => (matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k)) ≼
                    finSum nb (fun k => C i k ⊗ C i k)) :
    finSum na (fun i => finSum nb (fun k =>
      (two ⊗ ((matMul XA C i k ⊞ matMul C XB i k) ⊗ (matMul XA C i k ⊞ matMul C XB i k))) ⊘
        ((a i ⊗ b k) ⊗ (a i ⊞ b k)))) ≼
    four ⊗ ((finSum na a ⊞ finSum nb b) ⊟ (matTrace XA ⊞ matTrace XB)) := by
  -- Step 1: entrywise harmonic_block_lyapunov_scalar divided by (a_i * b_k) > 0
  have hstep1 :
      finSum na (fun i => finSum nb (fun k =>
        (two ⊗ ((matMul XA C i k ⊞ matMul C XB i k) ⊗ (matMul XA C i k ⊞ matMul C XB i k))) ⊘
          ((a i ⊗ b k) ⊗ (a i ⊞ b k)))) ≼
      finSum na (fun i => finSum nb (fun k =>
        ((two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i))) ⊘ b k) ⊞
        ((two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k))) ⊘ a i))) := by
    apply finSum_le; intro i; apply finSum_le; intro k
    have hsc := harmonic_block_lyapunov_scalar (ha i) (hb k) (matMul XA C i k) (matMul C XB i k)
    have hp_pos : (𝟎 : α) ≺ a i ⊗ b k := F.mul_pos _ _ (ha i) (hb k)
    have hdiv := div_le_div_of_nonneg_right hsc hp_pos
    have hai_ne : a i ≠ (𝟎 : α) := ne_zero_of_pos (ha i)
    have hbk_ne : b k ≠ (𝟎 : α) := ne_zero_of_pos (hb k)
    have hab_ne : a i ⊞ b k ≠ (𝟎 : α) := ne_zero_of_pos (add_pos (ha i) (hb k))
    have hp_ne : a i ⊗ b k ≠ (𝟎 : α) := ne_zero_of_pos hp_pos
    have hL : (two ⊗ (((matMul XA C i k ⊞ matMul C XB i k) ⊗ (matMul XA C i k ⊞ matMul C XB i k)) ⊘
        (a i ⊞ b k))) ⊘ (a i ⊗ b k) =
        (two ⊗ ((matMul XA C i k ⊞ matMul C XB i k) ⊗ (matMul XA C i k ⊞ matMul C XB i k))) ⊘
          ((a i ⊗ b k) ⊗ (a i ⊞ b k)) := by
      unfold div
      rw [inv_mul_rev (a i ⊗ b k) (a i ⊞ b k) hp_ne hab_ne, F.mul_assoc, F.mul_assoc]
      exact (F.mul_assoc two _ _).symm
    have hR : ((two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊘ a i)) ⊞
               (two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊘ b k))) ⊘ (a i ⊗ b k) =
        ((two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i))) ⊘ b k) ⊞
        ((two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k))) ⊘ a i) := by
      unfold div
      rw [right_distrib]
      congr 1
      · rw [inv_mul_rev (a i) (b k) hai_ne hbk_ne, inv_mul_rev (a i) (a i) hai_ne hai_ne]
        calc (two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊗ (invF (a i)))) ⊗
              ((invF (b k)) ⊗ (invF (a i)))
            = (two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊗ (invF (a i)))) ⊗
              ((invF (a i)) ⊗ (invF (b k))) := by rw [F.mul_comm (invF (b k))]
          _ = ((two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊗ (invF (a i)))) ⊗ (invF (a i))) ⊗
              (invF (b k)) := (F.mul_assoc _ _ _).symm
          _ = (two ⊗ (((matMul XA C i k ⊗ matMul XA C i k) ⊗ (invF (a i))) ⊗ (invF (a i)))) ⊗
              (invF (b k)) := by rw [F.mul_assoc two]
          _ = (two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊗ ((invF (a i)) ⊗ (invF (a i))))) ⊗
              (invF (b k)) := by rw [F.mul_assoc (matMul XA C i k ⊗ matMul XA C i k)]
      · rw [inv_mul_rev (a i) (b k) hai_ne hbk_ne, inv_mul_rev (b k) (b k) hbk_ne hbk_ne]
        calc (two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊗ (invF (b k)))) ⊗
              ((invF (b k)) ⊗ (invF (a i)))
            = ((two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊗ (invF (b k)))) ⊗ (invF (b k))) ⊗
              (invF (a i)) := (F.mul_assoc _ _ _).symm
          _ = (two ⊗ (((matMul C XB i k ⊗ matMul C XB i k) ⊗ (invF (b k))) ⊗ (invF (b k)))) ⊗
              (invF (a i)) := by rw [F.mul_assoc two]
          _ = (two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊗ ((invF (b k)) ⊗ (invF (b k))))) ⊗
              (invF (a i)) := by rw [F.mul_assoc (matMul C XB i k ⊗ matMul C XB i k)]
    rw [hL, hR] at hdiv
    exact hdiv
  -- Step 2: apply contraction bounds hcontrA and hcontrB
  have hstep2 :
      finSum na (fun i => finSum nb (fun k =>
        ((two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i))) ⊘ b k) ⊞
        ((two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k))) ⊘ a i))) ≼
      two ⊗ (finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ a i)) ⊞
             finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ b k))) := by
    rw [finSum_congr (fun i => finSum_add nb _ _), finSum_add, F.left_distrib two, F.add_comm]
    -- Part A: sum_{i,k} (2 * (XA C)_{ik}^2 / a_i^2) / b_k <= 2 * sum_{i,k} C_{ik}^2 / b_k
    have hA :
        finSum na (fun i => finSum nb (fun k =>
          (two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i))) ⊘ b k)) ≼
        two ⊗ finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ b k)) := by
      rw [finSum_comm, finSum_comm na nb (fun i k => (C i k ⊗ C i k) ⊘ b k)]
      have hL : finSum nb (fun k => finSum na (fun i =>
          (two ⊗ ((matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i))) ⊘ b k)) =
          two ⊗ finSum nb (fun k =>
            (finSum na (fun i => (matMul XA C i k ⊗ matMul XA C i k) ⊘ (a i ⊗ a i))) ⊘ b k) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro k
        unfold div
        rw [← finSum_mul_right, ← finSum_mul_left]
        apply finSum_congr; intro i
        exact F.mul_assoc two _ _
      have hR : two ⊗ finSum nb (fun k => finSum na (fun i => (C i k ⊗ C i k) ⊘ b k)) =
          two ⊗ finSum nb (fun k => (finSum na (fun i => C i k ⊗ C i k)) ⊘ b k) := by
        congr 1; apply finSum_congr; intro k
        unfold div; rw [← finSum_mul_right]
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left
        (finSum_le (fun k => div_le_div_of_nonneg_right (hcontrA k) (hb k)))
        (le_of_lt two_pos)
    -- Part B: sum_{i,k} (2 * (C XB)_{ik}^2 / b_k^2) / a_i <= 2 * sum_{i,k} C_{ik}^2 / a_i
    have hB :
        finSum na (fun i => finSum nb (fun k =>
          (two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k))) ⊘ a i)) ≼
        two ⊗ finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ a i)) := by
      have hL : finSum na (fun i => finSum nb (fun k =>
          (two ⊗ ((matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k))) ⊘ a i)) =
          two ⊗ finSum na (fun i =>
            (finSum nb (fun k => (matMul C XB i k ⊗ matMul C XB i k) ⊘ (b k ⊗ b k))) ⊘ a i) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro i
        unfold div
        rw [← finSum_mul_right, ← finSum_mul_left]
        apply finSum_congr; intro k
        exact F.mul_assoc two _ _
      have hR : two ⊗ finSum na (fun i => finSum nb (fun k => (C i k ⊗ C i k) ⊘ a i)) =
          two ⊗ finSum na (fun i => (finSum nb (fun k => C i k ⊗ C i k)) ⊘ a i) := by
        congr 1; apply finSum_congr; intro i
        unfold div; rw [← finSum_mul_right]
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left
        (finSum_le (fun i => div_le_div_of_nonneg_right (hcontrB i) (ha i)))
        (le_of_lt two_pos)
    exact add_le_add hB hA
  -- Step 3: combine with bipartite_lyapunov_offdiag_bound
  exact F.le_trans _ _ _ (F.le_trans _ _ _ hstep1 hstep2)
    (bipartite_lyapunov_offdiag_bound a b ha hb XA XB C hXA hXB hdiagA hdiagB)

end FiniteMatrixCore
end AKConjecture8

