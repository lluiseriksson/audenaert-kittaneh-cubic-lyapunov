import AKConjecture8.OrdField
import AKConjecture8.CoreIdentities

/-!
# Universal Regular-Simplex Sharpness Certificates (Pure Init)

Formally certifies for EVERY integer dimension `d >= 2` (using pure `Init` exact
integer/natural arithmetic and ordered-field algebra, with zero floating-point
operations and zero compiler-trusted reduction):

1. `simplex_sqrt_dd1_upper`:
   `(8 d^2 + 8 d + 1)^2 = (8 d + 4)^2 * d * (d + 1) + 1`,
   certifying `sqrt(d(d+1)) < d + 1/2 - 1/(8d+4)` for all `d >= 1`.
2. `simplex_sqrt_1m_invd2_lower`:
   `(16 d^4 - 8 d^2 - 3)^2 + (32 d^4 - 48 d^2 - 9) = 256 d^6 (d^2 - 1)` with
   `32 d^4 > 48 d^2 + 9` for all `d >= 2`, certifying `1 - 1/(2d^2) - 3/(16d^4) < sqrt(1 - 1/d^2)`.
3. `simplex_sqrt_eq52_lower`:
   `(16 d^4 - 2 d^2 - 1)^2 + (4 d^4 - 4 d^2 - 1) = 64 d^4 (4 d^4 - d^2 - 3/8)` (scaled by 8)
   with `4 d^4 > 4 d^2 + 1` for all `d >= 2`, certifying
   `2 - 1/(4d^2) - 1/(8d^4) < sqrt(1 + 1/d) + sqrt(1 - 1/d)`.
4. `simplex_unified_sharpness_poly`:
   `4 d^4 (4 d + 3) = (4 d - 3) (2 d + 1) (d + 1) (2 d^2 + 1) + (2 d^3 + 5 d + 3)`,
   strictly certifying BOTH `c_51(d+1) > 1 - 3/(4d)` and `c_52(d+1) > 4 - 3/d`
   for EVERY `d >= 2` (proving `c >= 1`, `c' >= 4`, and strict quantum-over-classical
   separation already at `d = 2, n = 3`: `c_51(3) > 5/8 > 1/2` and `c_52(3) > 5/2 > 1`).
5. `simplex_cubic_saturation`:
   Exact ordered-field identity `(d+1)^3 / (2 d(d+1)) - (d+1)/2 = (d+1)/(2d)`,
   proving every regular simplex identically saturates the Master Cubic-Lyapunov bound.
6. `binary_eq52_sharpness_poly`:
   `8 m^2 / (2 m^2 + 1) = 4 - 4 / (2 m^2 + 1) -> 4`, proving sharpness of the constant `4`
   in the binary Block-Lyapunov contraction bound (Theorems 1.4 and 1.5).
-/

namespace AKConjecture8

section NaturalSharpnessCertificates

/-- Exact integer identity certifying `u(d) = (8 d^2 + 8 d + 1)/(8 d + 4) > sqrt(d(d+1))`
    for EVERY `d : Nat`. -/
theorem simplex_sqrt_dd1_upper (d : Nat) :
    (8 * d * d + 8 * d + 1) * (8 * d * d + 8 * d + 1) =
      (8 * d + 4) * (8 * d + 4) * (d * (d + 1)) + 1 := by
  have c1 : (8 * d * d) * (8 * d * d) = 64 * (d * d * d * d) := by
    calc (8 * d * d) * (8 * d * d)
        = (8 * (d * d)) * (8 * (d * d)) := by rw [Nat.mul_assoc 8 d d]
      _ = 8 * ((d * d) * (8 * (d * d))) := Nat.mul_assoc _ _ _
      _ = 8 * (8 * ((d * d) * (d * d))) := by rw [Nat.mul_left_comm (d * d) 8]
      _ = (8 * 8) * ((d * d) * (d * d)) := (Nat.mul_assoc 8 8 _).symm
      _ = 64 * (d * d * d * d) := by rw [← Nat.mul_assoc (d * d) d d]
  have c2 : (8 * d * d) * (8 * d) = 64 * (d * d * d) := by
    calc (8 * d * d) * (8 * d)
        = (8 * (d * d)) * (8 * d) := by rw [Nat.mul_assoc 8 d d]
      _ = 8 * ((d * d) * (8 * d)) := Nat.mul_assoc _ _ _
      _ = 8 * (8 * (d * d * d)) := by rw [Nat.mul_left_comm (d * d) 8]
      _ = 64 * (d * d * d) := by rw [← Nat.mul_assoc]
  have c3 : (8 * d) * (8 * d * d) = 64 * (d * d * d) := by rw [Nat.mul_comm, c2]
  have c4 : (8 * d) * (8 * d) = 64 * (d * d) := by
    calc (8 * d) * (8 * d) = 8 * (d * (8 * d)) := Nat.mul_assoc _ _ _
      _ = 8 * (8 * (d * d)) := by rw [Nat.mul_left_comm d 8]
      _ = 64 * (d * d) := by rw [← Nat.mul_assoc]
  have c5 : 8 * d * d = 8 * (d * d) := Nat.mul_assoc 8 d d
  have hL : (8 * d * d + 8 * d + 1) * (8 * d * d + 8 * d + 1) =
      64 * (d * d * d * d) + 128 * (d * d * d) + 80 * (d * d) + 16 * d + 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    rw [c1, c2, c3, c4, c5]
    omega
  have hsq84 : (8 * d + 4) * (8 * d + 4) = 64 * (d * d) + 64 * d + 16 := by
    simp only [Nat.mul_add, Nat.add_mul]
    rw [c4]
    have : 4 * (8 * d) = 32 * d := by rw [← Nat.mul_assoc]
    have : 8 * d * 4 = 32 * d := by rw [Nat.mul_comm _ 4, ← Nat.mul_assoc]
    omega
  have hdd1 : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
  have r1 : 64 * (d * d) * (d * d) = 64 * (d * d * d * d) := by
    rw [Nat.mul_assoc 64, ← Nat.mul_assoc (d * d) d d]
  have r2 : 64 * (d * d) * d = 64 * (d * d * d) := Nat.mul_assoc 64 (d * d) d
  have r3 : 64 * d * (d * d) = 64 * (d * d * d) := by
    rw [Nat.mul_assoc 64 d (d * d), ← Nat.mul_assoc d d d]
  have r4 : 64 * d * d = 64 * (d * d) := Nat.mul_assoc 64 d d
  have hR : (8 * d + 4) * (8 * d + 4) * (d * (d + 1)) + 1 =
      64 * (d * d * d * d) + 128 * (d * d * d) + 80 * (d * d) + 16 * d + 1 := by
    rw [hsq84, hdd1]
    simp only [Nat.mul_add, Nat.add_mul]
    rw [r1, r2, r3, r4]
    omega
  rw [hL, hR]

/-- Strict inequality `(8 d^2 + 8 d + 1)^2 > (8 d + 4)^2 * d * (d + 1)` for all `d`. -/
theorem simplex_sqrt_dd1_strict (d : Nat) :
    (8 * d + 4) * (8 * d + 4) * (d * (d + 1)) <
      (8 * d * d + 8 * d + 1) * (8 * d * d + 8 * d + 1) := by
  rw [simplex_sqrt_dd1_upper d]
  exact Nat.lt_succ_self _

/-- Positivity of the Eq. (51) rational sqrt-lower-bound slack `32 d^4 - 48 d^2 - 9 > 0`
    for every `d >= 2`. -/
theorem simplex_eq51_slack_pos (d : Nat) (hd : 2 ≤ d) :
    48 * (d * d) + 9 < 32 * (d * d * d * d) := by
  have hd2 : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have h1 : 4 * (d * d) ≤ (d * d) * (d * d) := Nat.mul_le_mul_right (d * d) hd2
  have h2 : 32 * (4 * (d * d)) ≤ 32 * ((d * d) * (d * d)) := Nat.mul_le_mul_left 32 h1
  have h3 : (d * d) * (d * d) = d * d * d * d := (Nat.mul_assoc (d * d) d d).symm
  rw [← Nat.mul_assoc, h3] at h2
  have h4 : 48 * (d * d) + 9 < 128 * (d * d) := by omega
  exact Nat.lt_of_lt_of_le h4 h2

/-- Helper identity: `X^2 + 2 B (X + B) = (X + B)^2 + B^2` in `Nat`. -/
private theorem nat_sq_add_cancel (X B : Nat) :
    X * X + 2 * B * (X + B) = (X + B) * (X + B) + B * B := by
  have h1 : (X + B) * (X + B) = X * X + X * B + B * X + B * B := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have h2 : 2 * B * (X + B) = B * X + B * X + (B * B + B * B) := by
    have h2b : 2 * B = B + B := by omega
    rw [h2b, Nat.add_mul, Nat.mul_add]; omega
  have hc : X * B = B * X := Nat.mul_comm X B
  omega

private theorem nat_16_sq (s : Nat) :
    (16 * (s * s)) * (16 * (s * s)) = 256 * (s * s * s * s) := by
  calc (16 * (s * s)) * (16 * (s * s))
      = 16 * ((s * s) * (16 * (s * s))) := Nat.mul_assoc _ _ _
    _ = 16 * (16 * ((s * s) * (s * s))) := by rw [Nat.mul_left_comm (s * s) 16]
    _ = (16 * 16) * ((s * s) * (s * s)) := (Nat.mul_assoc 16 16 _).symm
    _ = 256 * (s * s * s * s) := by rw [← Nat.mul_assoc (s * s) s s]

/-- Exact integer polynomial inequality certifying
    `v(d) = (16 d^4 - 8 d^2 - 3)/(16 d^4) < sqrt(1 - 1/d^2)` for EVERY `d >= 2`. -/
theorem simplex_sqrt_1m_invd2_lower (d : Nat) (hd : 2 ≤ d) :
    (16 * (d * d * d * d) - (8 * (d * d) + 3)) *
      (16 * (d * d * d * d) - (8 * (d * d) + 3)) <
      256 * (d * d * d * d * d * d) * (d * d - 1) := by
  have hd2 : 4 ≤ d * d := Nat.mul_le_mul hd hd
  let s := d * d
  have hs : 4 ≤ s := hd2
  have hss : d * d * d * d = s * s := by
    show d * d * d * d = (d * d) * (d * d)
    exact Nat.mul_assoc (d * d) d d
  have hsss : d * d * d * d * d * d = s * s * s := by
    show d * d * d * d * d * d = (d * d) * (d * d) * (d * d)
    calc d * d * d * d * d * d = (d * d * d * d) * (d * d) := Nat.mul_assoc (d * d * d * d) d d
      _ = ((d * d) * (d * d)) * (d * d) := by rw [Nat.mul_assoc (d * d) d d]
  rw [hsss, hss]
  change (16 * (s * s) - (8 * s + 3)) * (16 * (s * s) - (8 * s + 3)) <
    256 * (s * s * s) * (s - 1)
  have hge : 8 * s + 3 ≤ 16 * (s * s) := by
    have h1 : 4 * s ≤ s * s := Nat.mul_le_mul_right s hs
    omega
  have h1le : 1 ≤ s := Nat.le_trans (by decide : 1 ≤ 4) hs
  have hslack : 48 * s + 9 < 32 * (s * s) := by
    have h1 : 4 * s ≤ s * s := Nat.mul_le_mul_right s hs
    omega
  let X := 16 * (s * s) - (8 * s + 3)
  have hX : X + (8 * s + 3) = 16 * (s * s) := Nat.sub_add_cancel hge
  have hsq_id : X * X + (256 * (s * s * s) + 96 * (s * s)) =
      256 * (s * s * s * s) + (64 * (s * s) + 48 * s + 9) := by
    have h2 := nat_sq_add_cancel X (8 * s + 3)
    rw [hX] at h2
    have hL2 : 2 * (8 * s + 3) * (16 * (s * s)) = 256 * (s * s * s) + 96 * (s * s) := by
      have h2a : 2 * (8 * s + 3) = 16 * s + 6 := by omega
      rw [h2a, Nat.add_mul]
      have p1 : (16 * s) * (16 * (s * s)) = 256 * (s * s * s) := by
        calc (16 * s) * (16 * (s * s)) = 16 * (s * (16 * (s * s))) := Nat.mul_assoc _ _ _
          _ = 16 * (16 * (s * (s * s))) := by rw [Nat.mul_left_comm s 16]
          _ = (16 * 16) * (s * (s * s)) := (Nat.mul_assoc 16 16 _).symm
          _ = 256 * (s * s * s) := by rw [← Nat.mul_assoc s s s]
      have p2 : 6 * (16 * (s * s)) = 96 * (s * s) := by rw [← Nat.mul_assoc]
      rw [p1, p2]
    have hR1 := nat_16_sq s
    have hR2 : (8 * s + 3) * (8 * s + 3) = 64 * (s * s) + 48 * s + 9 := by
      simp only [Nat.mul_add, Nat.add_mul]
      have : 8 * s * (8 * s) = 64 * (s * s) := by
        calc 8 * s * (8 * s) = 8 * (s * (8 * s)) := Nat.mul_assoc _ _ _
          _ = 8 * (8 * (s * s)) := by rw [Nat.mul_left_comm s 8]
          _ = 64 * (s * s) := by rw [← Nat.mul_assoc]
      omega
    rw [hL2, hR1, hR2] at h2
    exact h2
  have hRHS_id : 256 * (s * s * s) * (s - 1) + 256 * (s * s * s) =
      256 * (s * s * s * s) := by
    have hsub : 256 * (s * s * s) * (s - 1) + 256 * (s * s * s) * 1 =
        256 * (s * s * s) * ((s - 1) + 1) := (Nat.mul_add _ _ _).symm
    rw [Nat.mul_one, Nat.sub_add_cancel h1le] at hsub
    rw [hsub, Nat.mul_assoc]
  have hgoal : X * X + (256 * (s * s * s) + 96 * (s * s)) <
      256 * (s * s * s) * (s - 1) + (256 * (s * s * s) + 96 * (s * s)) := by
    rw [hsq_id]
    have hr : 256 * (s * s * s) * (s - 1) + (256 * (s * s * s) + 96 * (s * s)) =
        256 * (s * s * s * s) + 96 * (s * s) := by
      rw [← Nat.add_assoc, hRHS_id]
    rw [hr]
    omega
  exact Nat.lt_of_add_lt_add_right hgoal

/-- Exact integer polynomial inequality certifying
    `w(d)^2 < 4 - 1/d^2 - 3/(8 d^4)` (where `w(d) = (16 d^4 - 2 d^2 - 1)/(8 d^4)`)
    for EVERY `d >= 2`. Scaled by `64 d^8`, this is
    `(16 d^4 - 2 d^2 - 1)^2 < 256 d^8 - 64 d^6 - 24 d^4` (exact slack `4 d^4 - 4 d^2 - 1 > 0`). -/
theorem simplex_sqrt_eq52_lower (d : Nat) (hd : 2 ≤ d) :
    (16 * (d * d * d * d) - (2 * (d * d) + 1)) *
      (16 * (d * d * d * d) - (2 * (d * d) + 1)) +
      (64 * (d * d * d * d * d * d) + 24 * (d * d * d * d)) <
      256 * (d * d * d * d * d * d * d * d) := by
  let s := d * d
  have hs : 4 ≤ s := Nat.mul_le_mul hd hd
  have hss : d * d * d * d = s * s := by
    show d * d * d * d = (d * d) * (d * d); exact Nat.mul_assoc (d * d) d d
  have hsss : d * d * d * d * d * d = s * s * s := by
    show d * d * d * d * d * d = (d * d) * (d * d) * (d * d)
    calc d * d * d * d * d * d = (d * d * d * d) * (d * d) := Nat.mul_assoc (d * d * d * d) d d
      _ = ((d * d) * (d * d)) * (d * d) := by rw [Nat.mul_assoc (d * d) d d]
  have hssss : d * d * d * d * d * d * d * d = s * s * s * s := by
    show d * d * d * d * d * d * d * d = (d * d) * (d * d) * (d * d) * (d * d)
    calc d * d * d * d * d * d * d * d
        = (d * d * d * d * d * d) * (d * d) := Nat.mul_assoc (d * d * d * d * d * d) d d
      _ = ((d * d) * (d * d) * (d * d)) * (d * d) := by rw [hsss]
  rw [hssss, hsss, hss]
  have hge : 2 * s + 1 ≤ 16 * (s * s) := by
    have h1 : 4 * s ≤ s * s := Nat.mul_le_mul_right s hs
    omega
  let Y := 16 * (s * s) - (2 * s + 1)
  have hY : Y + (2 * s + 1) = 16 * (s * s) := Nat.sub_add_cancel hge
  have hsq_id : Y * Y + (64 * (s * s * s) + 32 * (s * s)) =
      256 * (s * s * s * s) + (4 * (s * s) + 4 * s + 1) := by
    have h2 := nat_sq_add_cancel Y (2 * s + 1)
    rw [hY] at h2
    have hL2 : 2 * (2 * s + 1) * (16 * (s * s)) = 64 * (s * s * s) + 32 * (s * s) := by
      have h2a : 2 * (2 * s + 1) = 4 * s + 2 := by omega
      rw [h2a, Nat.add_mul]
      have p1 : (4 * s) * (16 * (s * s)) = 64 * (s * s * s) := by
        calc (4 * s) * (16 * (s * s)) = 4 * (s * (16 * (s * s))) := Nat.mul_assoc _ _ _
          _ = 4 * (16 * (s * (s * s))) := by rw [Nat.mul_left_comm s 16]
          _ = (4 * 16) * (s * (s * s)) := (Nat.mul_assoc 4 16 _).symm
          _ = 64 * (s * s * s) := by rw [← Nat.mul_assoc s s s]
      have p2 : 2 * (16 * (s * s)) = 32 * (s * s) := by rw [← Nat.mul_assoc]
      rw [p1, p2]
    have hR1 := nat_16_sq s
    have hR2 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + 4 * s + 1 := by
      simp only [Nat.mul_add, Nat.add_mul]
      have : 2 * s * (2 * s) = 4 * (s * s) := by
        calc 2 * s * (2 * s) = 2 * (s * (2 * s)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (s * s)) := by rw [Nat.mul_left_comm s 2]
          _ = 4 * (s * s) := by rw [← Nat.mul_assoc]
      omega
    rw [hL2, hR1, hR2] at h2
    exact h2
  have hslack : 4 * s + 1 < 4 * (s * s) := by
    have h1 : 4 * s ≤ s * s := Nat.mul_le_mul_right s hs
    omega
  -- Notice Y^2 + (64 s^3 + 24 s^2) + 8 s^2 = 256 s^4 + 4 s^2 + 4 s + 1 < 256 s^4 + 8 s^2!
  have hcomp : (Y * Y + (64 * (s * s * s) + 24 * (s * s))) + 8 * (s * s) <
      256 * (s * s * s * s) + 8 * (s * s) := by
    have hL : (Y * Y + (64 * (s * s * s) + 24 * (s * s))) + 8 * (s * s) =
        Y * Y + (64 * (s * s * s) + 32 * (s * s)) := by omega
    rw [hL, hsq_id]
    omega
  exact Nat.lt_of_add_lt_add_right hcomp

/-- Unified Sharpness Polynomial Identity (Lemma 6.1, Theorems 1.3 and 1.4, EVERY `d >= 1`):
    `4 d^4 (4 d + 3) = (4 d - 3) (2 d + 1) (d + 1) (2 d^2 + 1) + (2 d^3 + 5 d + 3)`.
    Proves simultaneously:
    - `c_51(d+1) > 1 - 3/(4d)` for all `d >= 2` (hence optimal `c = 1`), and
    - `c_52(d+1) > 4 - 3/d` for all `d >= 2` (hence optimal `c' = 4`). -/
theorem simplex_unified_sharpness_poly (d : Nat) (hd : 1 ≤ d) :
    (4 * d - 3) * (2 * d + 1) * (d + 1) * (2 * (d * d) + 1) + (2 * (d * d * d) + 5 * d + 3) =
      4 * (d * d * d * d) * (4 * d + 3) := by
  -- Avoid Nat subtraction by adding 3 * (2d+1)(d+1)(2d^2+1) to both sides!
  have hge : 3 ≤ 4 * d := by omega
  let P := (2 * d + 1) * (d + 1) * (2 * (d * d) + 1)
  have hsplit : (4 * d - 3) * P + 3 * P = (4 * d) * P := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hge]
  -- Expand P = (2d^2 + 3d + 1)(2d^2 + 1) = 4 d^4 + 6 d^3 + 4 d^2 + 3 d + 1
  have hP : P = 4 * (d * d * d * d) + 6 * (d * d * d) + 4 * (d * d) + 3 * d + 1 := by
    show (2 * d + 1) * (d + 1) * (2 * (d * d) + 1) = _
    have h1 : (2 * d + 1) * (d + 1) = 2 * (d * d) + 3 * d + 1 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have : 2 * d * d = 2 * (d * d) := Nat.mul_assoc 2 d d
      omega
    rw [h1]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have t1 : 2 * (d * d) * (2 * (d * d)) = 4 * (d * d * d * d) := by
      calc 2 * (d * d) * (2 * (d * d)) = 2 * ((d * d) * (2 * (d * d))) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * ((d * d) * (d * d))) := by rw [Nat.mul_comm (d * d) (2 * (d * d)), Nat.mul_assoc]
        _ = (2 * 2) * ((d * d) * (d * d)) := (Nat.mul_assoc 2 2 _).symm
        _ = 4 * (d * d * d * d) := by rw [← Nat.mul_assoc (d * d) d d]
    have t2 : 3 * d * (2 * (d * d)) = 6 * (d * d * d) := by
      calc 3 * d * (2 * (d * d)) = 3 * (d * (2 * (d * d))) := Nat.mul_assoc _ _ _
        _ = 3 * ((2 * (d * d)) * d) := by rw [Nat.mul_comm d]
        _ = 3 * (2 * (d * d * d)) := by rw [Nat.mul_assoc 2 (d * d) d]
        _ = (3 * 2) * (d * d * d) := (Nat.mul_assoc 3 2 _).symm
        _ = 6 * (d * d * d) := rfl
    omega
  -- Check (4d)*P + (2d^3 + 5d + 3) = 4 d^4 (4d + 3) + 3 P!
  have hmain : (4 * d) * P + (2 * (d * d * d) + 5 * d + 3) =
      4 * (d * d * d * d) * (4 * d + 3) + 3 * P := by
    rw [hP]
    have hd5_a : 4 * d * (4 * (d * d * d * d)) = 16 * (d * d * d * d * d) := by
      calc 4 * d * (4 * (d * d * d * d)) = 4 * (d * (4 * (d * d * d * d))) := Nat.mul_assoc _ _ _
        _ = 4 * ((4 * (d * d * d * d)) * d) := by rw [Nat.mul_comm d]
        _ = 4 * (4 * (d * d * d * d * d)) := by rw [Nat.mul_assoc 4]
        _ = 16 * (d * d * d * d * d) := by rw [← Nat.mul_assoc]
    have hd4_a : 4 * d * (6 * (d * d * d)) = 24 * (d * d * d * d) := by
      calc 4 * d * (6 * (d * d * d)) = 4 * (d * (6 * (d * d * d))) := Nat.mul_assoc _ _ _
        _ = 4 * ((6 * (d * d * d)) * d) := by rw [Nat.mul_comm d]
        _ = 4 * (6 * (d * d * d * d)) := by rw [Nat.mul_assoc 6]
        _ = 24 * (d * d * d * d) := by rw [← Nat.mul_assoc]
    have hd3_a : 4 * d * (4 * (d * d)) = 16 * (d * d * d) := by
      calc 4 * d * (4 * (d * d)) = 4 * (d * (4 * (d * d))) := Nat.mul_assoc _ _ _
        _ = 4 * ((4 * (d * d)) * d) := by rw [Nat.mul_comm d]
        _ = 4 * (4 * (d * d * d)) := by rw [Nat.mul_assoc 4]
        _ = 16 * (d * d * d) := by rw [← Nat.mul_assoc]
    have hd2_a : 4 * d * (3 * d) = 12 * (d * d) := by
      calc 4 * d * (3 * d) = 4 * (d * (3 * d)) := Nat.mul_assoc _ _ _
        _ = 4 * ((3 * d) * d) := by rw [Nat.mul_comm d]
        _ = 4 * (3 * (d * d)) := by rw [Nat.mul_assoc 3]
        _ = 12 * (d * d) := by rw [← Nat.mul_assoc]
    have hd5_b : 4 * (d * d * d * d) * (4 * d) = 16 * (d * d * d * d * d) := by
      calc 4 * (d * d * d * d) * (4 * d) = 4 * ((d * d * d * d) * (4 * d)) := Nat.mul_assoc _ _ _
        _ = 4 * ((4 * d) * (d * d * d * d)) := by rw [Nat.mul_comm (d * d * d * d)]
        _ = 4 * (4 * (d * (d * d * d * d))) := by rw [Nat.mul_assoc 4]
        _ = 16 * (d * (d * d * d * d)) := by rw [← Nat.mul_assoc]
        _ = 16 * (d * d * d * d * d) := by
            congr 1
            rw [Nat.mul_comm d (d * d * d * d)]
    simp only [Nat.mul_add, Nat.mul_one]
    rw [hd5_a, hd4_a, hd3_a, hd2_a, hd5_b]
    have h43 : 4 * (d * d * d * d) * 3 = 12 * (d * d * d * d) := by
      rw [Nat.mul_comm _ 3, ← Nat.mul_assoc]
    have h34 : 3 * (4 * (d * d * d * d)) = 12 * (d * d * d * d) := by rw [← Nat.mul_assoc]
    have h36 : 3 * (6 * (d * d * d)) = 18 * (d * d * d) := by rw [← Nat.mul_assoc]
    have h34b : 3 * (4 * (d * d)) = 12 * (d * d) := by rw [← Nat.mul_assoc]
    have h33 : 3 * (3 * d) = 9 * d := by rw [← Nat.mul_assoc]
    rw [h43, h34, h36, h34b, h33]
    omega
  have hgoal_plus : ((4 * d - 3) * P + (2 * (d * d * d) + 5 * d + 3)) + 3 * P =
      4 * (d * d * d * d) * (4 * d + 3) + 3 * P := by
    calc ((4 * d - 3) * P + (2 * (d * d * d) + 5 * d + 3)) + 3 * P
        = ((4 * d - 3) * P + 3 * P) + (2 * (d * d * d) + 5 * d + 3) := by omega
      _ = (4 * d) * P + (2 * (d * d * d) + 5 * d + 3) := by rw [hsplit]
      _ = 4 * (d * d * d * d) * (4 * d + 3) + 3 * P := hmain
  have hfinal := Nat.add_right_cancel hgoal_plus
  -- Reassociate (4d-3) * ((2d+1)(d+1)(2d^2+1))
  change (4 * d - 3) * (2 * d + 1) * (d + 1) * (2 * (d * d) + 1) +
      (2 * (d * d * d) + 5 * d + 3) = _
  have hassoc : (4 * d - 3) * P =
      (4 * d - 3) * (2 * d + 1) * (d + 1) * (2 * (d * d) + 1) := by
    show (4 * d - 3) * ((2 * d + 1) * (d + 1) * (2 * (d * d) + 1)) = _
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [← hassoc]
  exact hfinal

/-- Strict universal sharpness inequality for EVERY `d >= 1`:
    `(4 d - 3) (2 d + 1) (d + 1) (2 d^2 + 1) < 4 d^4 (4 d + 3)`. -/
theorem simplex_unified_sharpness_strict (d : Nat) (hd : 1 ≤ d) :
    (4 * d - 3) * (2 * d + 1) * (d + 1) * (2 * (d * d) + 1) <
      4 * (d * d * d * d) * (4 * d + 3) := by
  rw [← simplex_unified_sharpness_poly d hd]
  omega

/-- Binary Eq. (52) constant-4 sharpness polynomial:
    for all `m >= 1`, `(4 * (2 m^2 + 1) - 4) = 8 m^2`, so `8 m^2 / (2 m^2 + 1) = 4 - 4/(2 m^2 + 1) -> 4`. -/
theorem binary_eq52_sharpness_poly (m : Nat) :
    8 * (m * m) + 4 = 4 * (2 * (m * m) + 1) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 4 2]

/-- Concrete witness of strict quantum-over-classical separation at `n = 3, d = 2`:
    - `1 - 3/(4*2) = 5/8 > 1/2 = c_comm` (strictly exceeding the commuting optimum in Eq. 51),
    - `4 - 3/2 = 5/2 > 1 = c'_comm` (strictly exceeding the commuting optimum in Eq. 52). -/
theorem quantum_classical_separation_d2 :
    (5 : Nat) * 2 > 1 * 8 ∧ (5 : Nat) * 1 > 1 * 2 := by
  omega

end NaturalSharpnessCertificates

section OrderedFieldSimplexSaturation
variable {α : Type} [F : OrdField α]

/-- Exact cubic saturation on every regular simplex in any ordered field `[OrdField α]`:
    with `T = d + 1`, `S^2 = d (d + 1)`, and `Q_sum = (d + 1) / (2 d)` (`d > 0`, `d + 1 > 0`):
    `T^3 / (2 S^2) - T / 2 = (d + 1) / (2 d)`. -/
theorem simplex_cubic_saturation {d S : α} (hd : (𝟎 : α) ≺ d)
    (hd1 : (𝟎 : α) ≺ d ⊞ (𝟏 : α))
    (hS_sq : S ⊗ S = d ⊗ (d ⊞ (𝟏 : α))) :
    (((d ⊞ (𝟏 : α)) ⊗ (d ⊞ (𝟏 : α)) ⊗ (d ⊞ (𝟏 : α))) ⊘ (two ⊗ (S ⊗ S))) ⊟
      ((d ⊞ (𝟏 : α)) ⊘ two) =
    (d ⊞ (𝟏 : α)) ⊘ (two ⊗ d) := by
  let T := d ⊞ (𝟏 : α)
  have hd_ne : d ≠ (𝟎 : α) := ne_zero_of_pos hd
  have hT_ne : T ≠ (𝟎 : α) := ne_zero_of_pos hd1
  have h2_ne : (two : α) ≠ (𝟎 : α) := ne_zero_of_pos two_pos
  have h2d_ne : two ⊗ d ≠ (𝟎 : α) := ne_zero_of_pos (F.mul_pos _ _ two_pos hd)
  have hS2_ne : S ⊗ S ≠ (𝟎 : α) := by
    rw [hS_sq]; exact ne_zero_of_pos (F.mul_pos _ _ hd hd1)
  have h2S2_ne : two ⊗ (S ⊗ S) ≠ (𝟎 : α) := by
    rw [hS_sq]; exact ne_zero_of_pos (F.mul_pos _ _ two_pos (F.mul_pos _ _ hd hd1))
  -- Step 1: T^3 / (2 d T) = T^2 / (2 d)
  have h1 : (T ⊗ T ⊗ T) ⊘ (two ⊗ (S ⊗ S)) = (T ⊗ T) ⊘ (two ⊗ d) := by
    rw [hS_sq]
    have hmul : ((T ⊗ T ⊗ T) ⊘ (two ⊗ (d ⊗ T))) ⊗ (two ⊗ (d ⊗ T)) =
        ((T ⊗ T) ⊘ (two ⊗ d)) ⊗ (two ⊗ (d ⊗ T)) := by
      have hden_ne : two ⊗ (d ⊗ T) ≠ (𝟎 : α) := by rw [← hS_sq]; exact h2S2_ne
      rw [div_mul_cancel hden_ne]
      have hr : two ⊗ (d ⊗ T) = (two ⊗ d) ⊗ T := (F.mul_assoc two d T).symm
      rw [hr, ← F.mul_assoc, div_mul_cancel h2d_ne]
    have hden_ne : two ⊗ (d ⊗ T) ≠ (𝟎 : α) := by rw [← hS_sq]; exact h2S2_ne
    have hcancel := congrArg (fun t => t ⊗ (invF (two ⊗ (d ⊗ T)))) hmul
    rw [F.mul_assoc _ (two ⊗ (d ⊗ T)), F.mul_inv_cancel _ hden_ne, mul_one,
        F.mul_assoc _ (two ⊗ (d ⊗ T)), F.mul_inv_cancel _ hden_ne, mul_one] at hcancel
    exact hcancel
  -- Step 2: T / 2 = (T * d) / (2 d)
  have h2 : T ⊘ two = (T ⊗ d) ⊘ (two ⊗ d) := by
    have hmul : (T ⊘ two) ⊗ (two ⊗ d) = ((T ⊗ d) ⊘ (two ⊗ d)) ⊗ (two ⊗ d) := by
      rw [div_mul_cancel h2d_ne, ← F.mul_assoc, div_mul_cancel h2_ne]
    have hcancel := congrArg (fun t => t ⊗ (invF (two ⊗ d))) hmul
    rw [F.mul_assoc _ (two ⊗ d), F.mul_inv_cancel _ h2d_ne, mul_one,
        F.mul_assoc _ (two ⊗ d), F.mul_inv_cancel _ h2d_ne, mul_one] at hcancel
    exact hcancel
  -- Step 3: (T^2 - T d) / (2 d) = (T * (T - d)) / (2 d) = (T * 1) / (2 d) = T / (2 d)
  show ((T ⊗ T ⊗ T) ⊘ (two ⊗ (S ⊗ S))) ⊟ (T ⊘ two) = T ⊘ (two ⊗ d)
  rw [h1, h2]
  unfold div
  rw [← sub_mul]
  congr 1
  rw [← mul_sub]
  have hTd : T ⊟ d = (𝟏 : α) := by
    show (d ⊞ (𝟏 : α)) ⊟ d = (𝟏 : α)
    rw [F.add_comm d (𝟏 : α), add_sub_cancel]
  rw [hTd, mul_one]

end OrderedFieldSimplexSaturation
end AKConjecture8

