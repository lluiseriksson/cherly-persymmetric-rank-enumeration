/-
  CherlyPersymmetric.lean -- Pure-Init Lean 4.36.0 formalization of the
  exact algebraic core resolving Jorgen Cherly (arXiv:1209.6006, 2012)
  and its all-q generalization to stacked 2 x k Hankel matrices over F_q.

  Zero external dependencies (Pure Init only, zero sorry, zero unsafe,
  zero native_decide, compiled with -DwarningAsError=true).
-/

namespace CherlyPersymmetric

/-- The q-integer `[n]_q = 1 + q + ... + q^(n-1)`. -/
def qint (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => qint q n + q ^ n

/-- The q-factorial `[n]_q! = [1]_q [2]_q ... [n]_q`. -/
def qfact (q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => qfact q n * qint q (n + 1)

/-- The Gaussian (q-binomial) coefficient defined by left q-Pascal recurrence. -/
def qbin (q : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbin q n (k + 1) + q ^ (n - k) * qbin q n k

/-- The closed-form subspace shift-expansion count
    `c_q(k, d, s) = q^(s(s-1)) * [k-d+1 choose s]_q * [d-1 choose s-1]_q`. -/
def cFormula (q k d s : Nat) : Nat :=
  q ^ (s * (s - 1)) * qbin q (k - d + 1) s * qbin q (d - 1) (s - 1)

/-- Sum of an `Int` list (structural recursion for clean proofs). -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Product of an `Int` list (structural recursion for clean proofs). -/
def listProd : List Int → Int
  | [] => 1
  | x :: xs => x * listProd xs

/-- `|GL_n(F_q)| = prod_{j=0}^{n-1} (q^n - q^j)` over `Int`. -/
def glOrderInt (q n : Nat) : Int :=
  listProd ((List.range n).map (fun j => (q : Int) ^ n - (q : Int) ^ j))

/-- `|GL_n(F_q)|` over `Nat`. -/
def glOrder (q n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc * (q ^ n - q ^ j)) 1

private theorem listSum_append (xs ys : List Int) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; omega

private theorem listProd_append (xs ys : List Int) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Int.mul_assoc]

private theorem listSum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; omega

private theorem listSum_map_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    listSum (xs.map (fun x => c * f x)) = c * listSum (xs.map f) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Int.mul_add]

private theorem choose2_succ (s : Nat) :
    (s + 1) * s / 2 = s * (s - 1) / 2 + s := by
  cases s with
  | zero => simp
  | succ k =>
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_comm (k + 1) k]
    change (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1)
    rw [h1]
    omega

private theorem two_mul_choose2 (m : Nat) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hsub : m + 1 - 1 = m := rfl
    rw [hsub, choose2_succ m, Nat.mul_add, ihm]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_comm (k + 1) k]
      change (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1)
      exact h1.symm

theorem qint_succ_left (q n : Nat) : qint q (n + 1) = 1 + q * qint q n := by
  induction n with
  | zero => simp [qint]
  | succ n ih =>
    change qint q (n + 1) + q ^ (n + 1) = 1 + q * (qint q n + q ^ n)
    rw [ih, Nat.mul_add, Nat.pow_succ]
    have hcomm : q * q ^ n = q ^ n * q := Nat.mul_comm q (q ^ n)
    omega

theorem qint_add (q a b : Nat) :
    qint q a + q ^ a * qint q b = qint q (a + b) := by
  induction b with
  | zero => simp [qint]
  | succ b ih =>
    rw [Nat.add_succ]
    change qint q a + q ^ a * (qint q b + q ^ b) = qint q (a + b) + q ^ (a + b)
    rw [Nat.mul_add, ← Nat.pow_add, ← Nat.add_assoc, ih]

theorem qint_mul_sub_one (q n : Nat) :
    ((q : Int) - 1) * (qint q n : Int) = (q : Int) ^ n - 1 := by
  induction n with
  | zero => simp [qint]
  | succ n ih =>
    have hstep : (qint q (n + 1) : Int) = (qint q n : Int) + (q : Int) ^ n := by
      simp [qint]
    rw [hstep, Int.mul_add, ih, Int.pow_succ, Int.sub_mul, Int.one_mul]
    have hcomm : (q : Int) * (q : Int) ^ n = (q : Int) ^ n * (q : Int) := Int.mul_comm _ _
    omega

theorem qbin_zero_of_lt (q : Nat) : ∀ n k, n < k → qbin q n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k + 1 := Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k)
    have h2 : n < k := Nat.lt_of_succ_lt_succ h
    simp [qbin, qbin_zero_of_lt q n (k + 1) h1, qbin_zero_of_lt q n k h2]

theorem qbin_self (q : Nat) : ∀ n, qbin q n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [qbin, qbin_zero_of_lt q n (n + 1) (Nat.lt_succ_self n), qbin_self q n]

theorem qbin_one (q : Nat) : ∀ n, qbin q n 1 = qint q n
  | 0 => rfl
  | n + 1 => by
    simp [qbin, qint, qbin_one q n]

theorem qbin_pascal_left (q n k : Nat) :
    qbin q (n + 1) (k + 1) = qbin q n (k + 1) + q ^ (n - k) * qbin q n k := rfl

theorem qbin_pascal_right (q : Nat) : ∀ n k,
    qbin q (n + 1) (k + 1) = q ^ (k + 1) * qbin q n (k + 1) + qbin q n k
  | 0, 0 => by simp [qbin]
  | 0, _ + 1 => by simp [qbin]
  | n + 1, 0 => by
    change qbin q (n + 2) 1 = q ^ 1 * qbin q (n + 1) 1 + qbin q (n + 1) 0
    rw [qbin_one q (n + 2), qbin_one q (n + 1)]
    have h0 : qbin q (n + 1) 0 = 1 := rfl
    rw [h0, Nat.pow_one, qint_succ_left q (n + 1), Nat.add_comm]
  | n + 1, k + 1 => by
    by_cases hle : n < k + 1
    · have h1 : qbin q (n + 1) (k + 2) = 0 :=
        qbin_zero_of_lt q (n + 1) (k + 2) (Nat.succ_lt_succ hle)
      have h2 : qbin q (n + 2) (k + 2) = qbin q (n + 1) (k + 1) := by
        rw [qbin_pascal_left, h1, Nat.zero_add]
        by_cases heq : n + 1 = k + 1
        · rw [heq, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
        · have hlt : n + 1 < k + 1 := by omega
          rw [qbin_zero_of_lt q (n + 1) (k + 1) hlt, Nat.mul_zero]
      rw [h2, h1, Nat.mul_zero, Nat.zero_add]
    · have hge : k + 1 ≤ n := Nat.le_of_not_lt hle
      have hL1 : qbin q (n + 2) (k + 2) =
          qbin q (n + 1) (k + 2) + q ^ (n - k) * qbin q (n + 1) (k + 1) := by
        have := qbin_pascal_left q (n + 1) (k + 1)
        have hexp : n + 1 - (k + 1) = n - k := by omega
        rw [hexp] at this
        exact this
      have hR1 : qbin q (n + 1) (k + 2) =
          q ^ (k + 2) * qbin q n (k + 2) + qbin q n (k + 1) :=
        qbin_pascal_right q n (k + 1)
      have hR2 : qbin q (n + 1) (k + 1) =
          q ^ (k + 1) * qbin q n (k + 1) + qbin q n k :=
        qbin_pascal_right q n k
      have hL2 : qbin q (n + 1) (k + 2) =
          qbin q n (k + 2) + q ^ (n - (k + 1)) * qbin q n (k + 1) :=
        qbin_pascal_left q n (k + 1)
      have hL3 : qbin q (n + 1) (k + 1) =
          qbin q n (k + 1) + q ^ (n - k) * qbin q n k :=
        qbin_pascal_left q n k
      have hpow_comb : q ^ (k + 2) * (q ^ (n - (k + 1)) * qbin q n (k + 1)) =
          q ^ (n - k) * (q ^ (k + 1) * qbin q n (k + 1)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        have : k + 2 + (n - (k + 1)) = n - k + (k + 1) := by omega
        rw [this]
      calc qbin q (n + 2) (k + 2)
          = qbin q (n + 1) (k + 2) + q ^ (n - k) * qbin q (n + 1) (k + 1) := hL1
        _ = (q ^ (k + 2) * qbin q n (k + 2) + qbin q n (k + 1))
            + q ^ (n - k) * (q ^ (k + 1) * qbin q n (k + 1) + qbin q n k) := by
              rw [hR1, hR2]
        _ = (q ^ (k + 2) * qbin q n (k + 2) + q ^ (k + 2) * (q ^ (n - (k + 1)) * qbin q n (k + 1)))
            + (qbin q n (k + 1) + q ^ (n - k) * qbin q n k) := by
              rw [Nat.mul_add, ← hpow_comb]; omega
        _ = q ^ (k + 2) * (qbin q n (k + 2) + q ^ (n - (k + 1)) * qbin q n (k + 1))
            + (qbin q n (k + 1) + q ^ (n - k) * qbin q n k) := by
              rw [← Nat.mul_add]
        _ = q ^ (k + 2) * qbin q (n + 1) (k + 2) + qbin q (n + 1) (k + 1) := by
              rw [← hL2, ← hL3]

theorem qbin_absorption (q : Nat) : ∀ n k,
    qbin q n (k + 1) * qint q (k + 1) = qbin q n k * qint q (n - k)
  | 0, _ => by simp [qbin, qint]
  | n + 1, 0 => by simp [qbin, qbin_one, qint]
  | n + 1, k + 1 => by
    by_cases hgt : n < k + 1
    · have h1 : qbin q (n + 1) (k + 2) = 0 :=
        qbin_zero_of_lt q (n + 1) (k + 2) (Nat.succ_lt_succ hgt)
      by_cases heq : n + 1 = k + 1
      · have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [h1, hsub, Nat.zero_mul, qint, Nat.mul_zero]
      · have hlt2 : n + 1 < k + 1 := by omega
        rw [h1, qbin_zero_of_lt q (n + 1) (k + 1) hlt2, Nat.zero_mul, Nat.zero_mul]
    · have hle : k + 1 ≤ n := Nat.le_of_not_lt hgt
      have hsub_eq : n + 1 - (k + 1) = n - k := by omega
      have ih1 := qbin_absorption q n (k + 1)
      have ih2 := qbin_absorption q n k
      rw [hsub_eq, qbin_pascal_left q n (k + 1), qbin_pascal_right q n k]
      rw [Nat.add_mul, Nat.mul_assoc, ih1, Nat.add_mul]
      have hmid1 : q ^ (n - (k + 1)) * (qbin q n (k + 1) * qint q (k + 2)) =
          qbin q n (k + 1) * (q ^ (n - (k + 1)) * qint q (k + 2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (q ^ (n - (k + 1))), Nat.mul_assoc]
      have hmid2 : qbin q n (k + 1) * qint q (n - (k + 1)) +
          qbin q n (k + 1) * (q ^ (n - (k + 1)) * qint q (k + 2)) =
          qbin q n (k + 1) * qint q (n + 1) := by
        rw [← Nat.mul_add, qint_add]
        have : n - (k + 1) + (k + 2) = n + 1 := by omega
        rw [this]
      rw [hmid1, hmid2]
      have hsplit_n1 : qint q (n + 1) = qint q (k + 1) + q ^ (k + 1) * qint q (n - k) := by
        rw [qint_add]
        have : k + 1 + (n - k) = n + 1 := by omega
        rw [this]
      rw [hsplit_n1, Nat.mul_add, ih2]
      have hcomm : qbin q n (k + 1) * (q ^ (k + 1) * qint q (n - k)) =
          q ^ (k + 1) * qbin q n (k + 1) * qint q (n - k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (qbin q n (k + 1)), Nat.mul_assoc]
      rw [hcomm, Nat.add_comm]

theorem qbin_factorial_mul (q : Nat) : ∀ n k, k ≤ n →
    qbin q n k * qfact q k * qfact q (n - k) = qfact q n
  | _, 0, _ => by simp [qbin, qfact]
  | n, k + 1, hle => by
    have ih := qbin_factorial_mul q n k (Nat.le_of_succ_le hle)
    have hab := qbin_absorption q n k
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hqf : qfact q (n - k) = qfact q (n - (k + 1)) * qint q (n - k) := by
      rw [hsub]; rfl
    have hcalc : qbin q n (k + 1) * qfact q (k + 1) * qfact q (n - (k + 1)) =
        qbin q n (k + 1) * qint q (k + 1) * qfact q k * qfact q (n - (k + 1)) := by
      change qbin q n (k + 1) * (qfact q k * qint q (k + 1)) * qfact q (n - (k + 1)) = _
      have : qbin q n (k + 1) * (qfact q k * qint q (k + 1)) =
          qbin q n (k + 1) * qint q (k + 1) * qfact q k := by
        rw [Nat.mul_assoc, Nat.mul_comm (qfact q k), ← Nat.mul_assoc]
      rw [this]
    rw [hcalc, hab]
    have hreorder : qbin q n k * qint q (n - k) * qfact q k * qfact q (n - (k + 1)) =
        qbin q n k * qfact q k * (qfact q (n - (k + 1)) * qint q (n - k)) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      congr 1
      rw [Nat.mul_comm (qint q (n - k)), Nat.mul_assoc]
    rw [hreorder, ← hqf, ih]

/-- Theorem 1 (base case `d = 1`): `c_q(k, 1, 1) = [k]_q`. -/
theorem cFormula_d1 (q k : Nat) (hk : 1 ≤ k) :
    cFormula q k 1 1 = qint q k := by
  unfold cFormula
  have h1 : k - 1 + 1 = k := by omega
  have h0 : 1 * (1 - 1) = 0 := rfl
  have h2 : qbin q (1 - 1) (1 - 1) = 1 := rfl
  rw [h0, h1, h2, Nat.pow_zero, Nat.one_mul, Nat.mul_one, qbin_one]

/-- Theorem 1 (`s = 1` recurrence branch, all `q, k, d` with `2 ≤ d < k`). -/
theorem cFormula_s1_recurrence (q k d : Nat) (hd : 2 ≤ d) (hk : d < k) :
    cFormula q k d 1 + cFormula q (k - 2) (d - 1) 1
    = cFormula q (k - 1) d 1 + cFormula q (k - 1) (d - 1) 1 := by
  have h_one : ∀ a b, cFormula q a b 1 = qint q (a - b + 1) := by
    intro a b
    unfold cFormula
    have h0 : qbin q (b - 1) 0 = 1 := by cases (b - 1) <;> rfl
    have he : 1 * (1 - 1) = 0 := rfl
    rw [he, Nat.pow_zero, Nat.one_mul, show (1 - 1 : Nat) = 0 from rfl, h0, Nat.mul_one, qbin_one]
  rw [h_one, h_one, h_one, h_one]
  have h2 : k - 1 - d + 1 = k - d := by omega
  have h3 : k - 1 - (d - 1) + 1 = k - d + 1 := by omega
  have h4 : k - 2 - (d - 1) + 1 = k - d := by omega
  rw [h2, h3, h4]
  exact Nat.add_comm _ _

/-- Theorem 1 (general 4-term recurrence, all `q, k, d, s` with `2 ≤ d < k`, `2 ≤ s`). -/
theorem cFormula_four_term_recurrence (q k d s : Nat)
    (hd : 2 ≤ d) (hk : d < k) (hs : 2 ≤ s) :
    cFormula q k d s
      + q ^ (s - 1) * cFormula q (k - 2) (d - 1) s
      + q ^ (s - 2) * cFormula q (k - 1) (d - 1) (s - 1)
    = cFormula q (k - 1) d s
      + q ^ (s - 1) * cFormula q (k - 1) (d - 1) s
      + q ^ (k - d) * cFormula q (k - 1) (d - 1) (s - 1)
      + q ^ (s - 2) * cFormula q (k - 2) (d - 1) (s - 1) := by
  let r := k - d
  let m := d - 2
  let u := s - 2
  have hs_eq : s = u + 2 := by omega
  have h1 : k - d + 1 = r + 1 := rfl
  have h2 : d - 1 = m + 1 := by omega
  have h3 : s - 1 = u + 1 := by omega
  have h4 : k - 1 - d + 1 = r := by omega
  have h9 : s - 2 = u := rfl
  have hPL : qbin q (r + 1) (u + 2) = qbin q r (u + 2) + q ^ (r - (u + 1)) * qbin q r (u + 1) :=
    qbin_pascal_left q r (u + 1)
  have hPLu : qbin q (r + 1) (u + 1) = qbin q r (u + 1) + q ^ (r - u) * qbin q r u :=
    qbin_pascal_left q r u
  have hPR : qbin q (r + 1) (u + 1) = q ^ (u + 1) * qbin q r (u + 1) + qbin q r u :=
    qbin_pascal_right q r u
  have hPM : qbin q (m + 1) (u + 1) = q ^ (u + 1) * qbin q m (u + 1) + qbin q m u :=
    qbin_pascal_right q m u
  unfold cFormula
  have hm_sub : m + 1 - 1 = m := rfl
  have hu_sub : u + 1 - 1 = u := rfl
  have hk2m : k - 2 - (m + 1) + 1 = r := by omega
  have hk1m : k - 1 - (m + 1) + 1 = r + 1 := by omega
  rw [h1, h4, h2, h3, h9, hs_eq, hm_sub, hu_sub, hk2m, hk1m]
  change q ^ ((u + 2) * (u + 1)) * qbin q (r + 1) (u + 2) * qbin q (m + 1) (u + 1)
      + q ^ (u + 1) * (q ^ ((u + 2) * (u + 1)) * qbin q r (u + 2) * qbin q m (u + 1))
      + q ^ u * (q ^ ((u + 1) * u) * qbin q (r + 1) (u + 1) * qbin q m u)
    = q ^ ((u + 2) * (u + 1)) * qbin q r (u + 2) * qbin q (m + 1) (u + 1)
      + q ^ (u + 1) * (q ^ ((u + 2) * (u + 1)) * qbin q (r + 1) (u + 2) * qbin q m (u + 1))
      + q ^ r * (q ^ ((u + 1) * u) * qbin q (r + 1) (u + 1) * qbin q m u)
      + q ^ u * (q ^ ((u + 1) * u) * qbin q r (u + 1) * qbin q m u)
  by_cases hru : u + 1 ≤ r
  · have hmul_step : (u + 2) * (u + 1) = (u + 1) * u + 2 * (u + 1) := by
      rw [Nat.add_mul, Nat.mul_comm (u + 1) u]
    have hD1 : q ^ ((u + 2) * (u + 1)) * (q ^ (r - (u + 1)) * qbin q r (u + 1)) * qbin q (m + 1) (u + 1) =
        q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * qbin q (m + 1) (u + 1) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have : (u + 2) * (u + 1) + (r - (u + 1)) = (u + 1) * u + (u + 1) + r := by omega
      rw [this]
    have hD2 : q ^ (u + 1) * (q ^ ((u + 2) * (u + 1)) * (q ^ (r - (u + 1)) * qbin q r (u + 1)) * qbin q m (u + 1)) =
        q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * (q ^ (u + 1) * qbin q m (u + 1)) := by
      have hexp : (u + 1) + ((u + 2) * (u + 1) + (r - (u + 1))) =
          (u + 1) * u + (u + 1) + r + (u + 1) := by omega
      calc q ^ (u + 1) * (q ^ ((u + 2) * (u + 1)) * (q ^ (r - (u + 1)) * qbin q r (u + 1)) * qbin q m (u + 1))
          = q ^ (u + 1) * q ^ ((u + 2) * (u + 1)) * q ^ (r - (u + 1)) * qbin q r (u + 1) * qbin q m (u + 1) := by
              simp only [Nat.mul_assoc]
        _ = q ^ ((u + 1) + ((u + 2) * (u + 1) + (r - (u + 1)))) * qbin q r (u + 1) * qbin q m (u + 1) := by
              rw [Nat.mul_assoc (q ^ (u + 1)), ← Nat.pow_add, ← Nat.pow_add]
        _ = q ^ ((u + 1) * u + (u + 1) + r + (u + 1)) * qbin q r (u + 1) * qbin q m (u + 1) := by
              rw [hexp]
        _ = q ^ ((u + 1) * u + (u + 1) + r) * q ^ (u + 1) * qbin q r (u + 1) * qbin q m (u + 1) := by
              rw [Nat.pow_add]
        _ = q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * (q ^ (u + 1) * qbin q m (u + 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hD3 : q ^ r * (q ^ ((u + 1) * u) * (q ^ (u + 1) * qbin q r (u + 1)) * qbin q m u) =
        q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * qbin q m u := by
      have hexp : r + (u + 1) * u + (u + 1) = (u + 1) * u + (u + 1) + r := by omega
      calc q ^ r * (q ^ ((u + 1) * u) * (q ^ (u + 1) * qbin q r (u + 1)) * qbin q m u)
          = q ^ r * q ^ ((u + 1) * u) * q ^ (u + 1) * qbin q r (u + 1) * qbin q m u := by
              simp only [Nat.mul_assoc]
        _ = q ^ (r + (u + 1) * u + (u + 1)) * qbin q r (u + 1) * qbin q m u := by
              rw [← Nat.pow_add, ← Nat.pow_add]
        _ = q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * qbin q m u := by
              rw [hexp]
    have hD5 : q ^ u * (q ^ ((u + 1) * u) * (q ^ (r - u) * qbin q r u) * qbin q m u) =
        q ^ r * (q ^ ((u + 1) * u) * qbin q r u * qbin q m u) := by
      have : u + (u + 1) * u + (r - u) = r + (u + 1) * u := by omega
      calc q ^ u * (q ^ ((u + 1) * u) * (q ^ (r - u) * qbin q r u) * qbin q m u)
          = q ^ (u + (u + 1) * u + (r - u)) * qbin q r u * qbin q m u := by
              rw [Nat.pow_add, Nat.pow_add]; simp only [Nat.mul_assoc]
        _ = q ^ (r + (u + 1) * u) * qbin q r u * qbin q m u := by rw [this]
        _ = q ^ r * (q ^ ((u + 1) * u) * qbin q r u * qbin q m u) := by
              rw [Nat.pow_add]; simp only [Nat.mul_assoc]
    have hL1 : q ^ ((u + 2) * (u + 1)) * qbin q (r + 1) (u + 2) * qbin q (m + 1) (u + 1) =
        q ^ ((u + 2) * (u + 1)) * qbin q r (u + 2) * qbin q (m + 1) (u + 1)
        + q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * (q ^ (u + 1) * qbin q m (u + 1))
        + q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * qbin q m u := by
      rw [hPL, Nat.mul_add, Nat.add_mul, hD1, hPM, Nat.mul_add (q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1))]
      omega
    have hL3 : q ^ u * (q ^ ((u + 1) * u) * qbin q (r + 1) (u + 1) * qbin q m u) =
        q ^ u * (q ^ ((u + 1) * u) * qbin q r (u + 1) * qbin q m u)
        + q ^ r * (q ^ ((u + 1) * u) * qbin q r u * qbin q m u) := by
      rw [hPLu, Nat.mul_add, Nat.add_mul, Nat.mul_add, hD5]
    have hR2 : q ^ (u + 1) * (q ^ ((u + 2) * (u + 1)) * qbin q (r + 1) (u + 2) * qbin q m (u + 1)) =
        q ^ (u + 1) * (q ^ ((u + 2) * (u + 1)) * qbin q r (u + 2) * qbin q m (u + 1))
        + q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * (q ^ (u + 1) * qbin q m (u + 1)) := by
      rw [hPL, Nat.mul_add, Nat.add_mul, Nat.mul_add, hD2]
    have hR3 : q ^ r * (q ^ ((u + 1) * u) * qbin q (r + 1) (u + 1) * qbin q m u) =
        q ^ ((u + 1) * u + (u + 1) + r) * qbin q r (u + 1) * qbin q m u
        + q ^ r * (q ^ ((u + 1) * u) * qbin q r u * qbin q m u) := by
      rw [hPR, Nat.mul_add, Nat.add_mul, Nat.mul_add, hD3]
    rw [hL1, hL3, hR2, hR3]
    omega
  · have hz1 : qbin q (r + 1) (u + 2) = 0 := qbin_zero_of_lt q (r + 1) (u + 2) (by omega)
    have hz2 : qbin q r (u + 2) = 0 := qbin_zero_of_lt q r (u + 2) (by omega)
    have hz3 : qbin q r (u + 1) = 0 := qbin_zero_of_lt q r (u + 1) (by omega)
    rw [hz1, hz2, hz3]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    by_cases hru2 : r < u
    · have hz4 : qbin q (r + 1) (u + 1) = 0 := qbin_zero_of_lt q (r + 1) (u + 1) (by omega)
      rw [hz4]; simp
    · have hreq : r = u := by omega
      rw [hreq]

/-- Cauchy's finite q-binomial theorem: all `q, N : Nat`, `z : Int`. -/
def qbinTerm (q N s : Nat) (z : Int) : Int :=
  (-1 : Int) ^ s * (q : Int) ^ (s * (s - 1) / 2) * (qbin q N s : Int) * z ^ s

def qbinSum (q N : Nat) (z : Int) : Int :=
  listSum ((List.range (N + 1)).map (fun s => qbinTerm q N s z))

def qbinProd (q N : Nat) (z : Int) : Int :=
  listProd ((List.range N).map (fun j => 1 - z * (q : Int) ^ j))

theorem qbin_theorem (q : Nat) : ∀ N (z : Int), qbinSum q N z = qbinProd q N z
  | 0, _ => by
    simp [qbinSum, qbinProd, qbinTerm, qbin, listSum, listProd]
  | N + 1, z => by
    have hprod_l : qbinProd q (N + 1) z = (1 - z) * qbinProd q N (z * (q : Int)) := by
      unfold qbinProd
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      change (1 - z * (q : Int) ^ 0) *
          listProd ((List.range N).map ((fun j => 1 - z * (q : Int) ^ j) ∘ Nat.succ)) =
        (1 - z) * listProd ((List.range N).map (fun j => 1 - (z * (q : Int)) * (q : Int) ^ j))
      rw [Int.pow_zero, Int.mul_one]
      congr 1
      apply congrArg listProd
      apply List.map_congr_left
      intro j _
      change 1 - z * (q : Int) ^ (j + 1) = 1 - (z * (q : Int)) * (q : Int) ^ j
      rw [Int.pow_succ, Int.mul_comm ((q : Int) ^ j) (q : Int), ← Int.mul_assoc]
    have hterm_r : ∀ k,
        qbinTerm q (N + 1) (k + 1) z =
        qbinTerm q N (k + 1) (z * (q : Int)) + (-z) * qbinTerm q N k (z * (q : Int)) := by
      intro k
      unfold qbinTerm
      rw [qbin_pascal_right q N k]
      push_cast
      have hch := choose2_succ k
      rw [hch, Int.pow_add]
      have hpowz1 : (z * (q : Int)) ^ (k + 1) = (q : Int) ^ (k + 1) * z ^ (k + 1) := by
        rw [Int.mul_pow, Int.mul_comm]
      have hpowz2 : (z * (q : Int)) ^ k = (q : Int) ^ k * z ^ k := by
        rw [Int.mul_pow, Int.mul_comm]
      rw [hpowz1, hpowz2, Int.pow_succ z k]
      rw [Int.mul_add, Int.add_mul]
      congr 1
      · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      · rw [Int.pow_add (q : Int) (k * (k - 1) / 2) k]
        simp only [Int.pow_one, Int.neg_mul, Int.one_mul, Int.mul_neg,
          Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hsplit : qbinSum q (N + 1) z =
        1 + listSum ((List.range (N + 1)).map (fun k => qbinTerm q (N + 1) (k + 1) z)) := by
      unfold qbinSum
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      change qbinTerm q (N + 1) 0 z +
          listSum ((List.range (N + 1)).map (fun k => qbinTerm q (N + 1) (k + 1) z)) = _
      simp [qbinTerm, qbin]
    have htail : 1 + listSum ((List.range (N + 1)).map (fun k => qbinTerm q N (k + 1) (z * (q : Int)))) =
        qbinSum q N (z * (q : Int)) := by
      have hlast : qbinTerm q N (N + 1) (z * (q : Int)) = 0 := by
        simp [qbinTerm, qbin_zero_of_lt q N (N + 1) (Nat.lt_succ_self N)]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, listSum_append]
      simp only [listSum, hlast, Int.add_zero]
      unfold qbinSum
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      change 1 + listSum ((List.range N).map (fun k => qbinTerm q N (k + 1) (z * (q : Int)))) =
        qbinTerm q N 0 (z * (q : Int)) +
          listSum ((List.range N).map (fun k => qbinTerm q N (k + 1) (z * (q : Int))))
      simp [qbinTerm, qbin]
    have hsum_r : listSum ((List.range (N + 1)).map (fun k => qbinTerm q (N + 1) (k + 1) z)) =
        listSum ((List.range (N + 1)).map (fun k => qbinTerm q N (k + 1) (z * (q : Int))))
        + (-z) * qbinSum q N (z * (q : Int)) := by
      have hm : (List.range (N + 1)).map (fun k => qbinTerm q (N + 1) (k + 1) z) =
          (List.range (N + 1)).map (fun k =>
            qbinTerm q N (k + 1) (z * (q : Int)) + (-z) * qbinTerm q N k (z * (q : Int))) := by
        apply List.map_congr_left
        intro k _
        exact hterm_r k
      rw [hm, listSum_map_add, listSum_map_mul_left]
      rfl
    rw [hsplit, hsum_r, ← Int.add_assoc, htail, hprod_l, ← qbin_theorem q N (z * (q : Int))]
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul]
    omega

private theorem listProd_eq_zero_of_mem : ∀ (xs : List Int), (0 : Int) ∈ xs → listProd xs = 0
  | [], h => by cases h
  | x :: xs, h => by
    simp only [listProd]
    cases h with
    | head => simp
    | tail _ hmem =>
      rw [listProd_eq_zero_of_mem xs hmem, Int.mul_zero]

/-- Theorem 4(a) vanishing core: for all `q, k, u, n, m` with `n ≤ k` and `m ≤ u`,
    the cleared-denominator q-binomial product vanishes identically. -/
theorem vanishing_product_zero (q k u n m : Nat) (hn : n ≤ k) (hm : m ≤ u) :
    listProd ((List.range (k + u + 1)).map (fun j => (q : Int) ^ (n + u) - (q : Int) ^ (m + j))) = 0 := by
  apply listProd_eq_zero_of_mem
  have hj_lt : n + u - m < k + u + 1 := by omega
  refine List.mem_map.mpr ⟨n + u - m, List.mem_range.mpr hj_lt, ?_⟩
  have heq : m + (n + u - m) = n + u := by omega
  rw [heq, Int.sub_self]

theorem glOrder_cast_eq (q n : Nat) (hq : 1 ≤ q) :
    (glOrder q n : Int) = glOrderInt q n := by
  have haux : ∀ (xs : List Nat) (a : Nat), (∀ x ∈ xs, x < n) →
      ((xs.foldl (fun acc j => acc * (q ^ n - q ^ j)) a : Nat) : Int) =
      (a : Int) * listProd (xs.map (fun j => (q : Int) ^ n - (q : Int) ^ j)) := by
    intro xs
    induction xs with
    | nil => intro a _; simp [listProd]
    | cons x xs ih =>
      intro a hxs
      have hx : x < n := hxs x List.mem_cons_self
      have hpow_le : q ^ x ≤ q ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hx)
      have hsub : ((q ^ n - q ^ x : Nat) : Int) = (q : Int) ^ n - (q : Int) ^ x := by
        rw [Int.ofNat_sub hpow_le]; simp
      simp only [List.foldl_cons, List.map_cons, listProd]
      rw [ih (a * (q ^ n - q ^ x)) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
      push_cast
      rw [hsub, Int.mul_assoc]
  unfold glOrder glOrderInt
  have h := haux (List.range n) 1 (fun x hx => List.mem_range.mp hx)
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul] at h
  exact h

theorem glOrderInt_eq_qfact (q n : Nat) :
    glOrderInt q n =
      (q : Int) ^ (n * (n - 1) / 2) * ((q : Int) - 1) ^ n * (qfact q n : Int) := by
  unfold glOrderInt
  have hgen : ∀ m, m ≤ n →
      listProd ((List.range m).map (fun j => (q : Int) ^ n - (q : Int) ^ j)) =
      (q : Int) ^ (m * (m - 1) / 2) * ((q : Int) - 1) ^ m *
        listProd ((List.range m).map (fun j => (qint q (n - j) : Int))) := by
    intro m hm
    induction m with
    | zero => simp [listProd]
    | succ m ihm =>
      have ih := ihm (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, listProd_append]
      rw [List.map_append, List.map_cons, List.map_nil, listProd_append]
      simp only [listProd, Int.mul_one]
      rw [ih, show m + 1 - 1 = m from rfl, choose2_succ m, Int.pow_add,
          Int.pow_succ ((q : Int) - 1) m]
      have hfac : (q : Int) ^ n - (q : Int) ^ m =
          (q : Int) ^ m * ((q : Int) - 1) * (qint q (n - m) : Int) := by
        rw [Int.mul_assoc, qint_mul_sub_one q (n - m), Int.mul_sub, Int.mul_one, ← Int.pow_add]
        have : m + (n - m) = n := by omega
        rw [this]
      rw [hfac]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hgen n (Nat.le_refl n)]
  congr 1
  have hrev : ∀ m, listProd ((List.range m).map (fun j => (qint q (m - j) : Int))) = (qfact q m : Int) := by
    intro m
    induction m with
    | zero => simp [listProd, qfact]
    | succ m ihm =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [listProd, Nat.sub_zero]
      have hmap : (List.range m).map ((fun j => (qint q (m + 1 - j) : Int)) ∘ Nat.succ) =
          (List.range m).map (fun j => (qint q (m - j) : Int)) := by
        apply List.map_congr_left
        intro j _
        change (qint q (m + 1 - (j + 1)) : Int) = (qint q (m - j) : Int)
        have : m + 1 - (j + 1) = m - j := by omega
        rw [this]
      rw [hmap, ihm]
      change (qint q (m + 1) : Int) * (qfact q m : Int) = ((qfact q m * qint q (m + 1) : Nat) : Int)
      push_cast
      exact Int.mul_comm _ _
  exact hrev n

/-- Theorem 4(b) (Cherly Eq. (1.4) algebraic equivalence, all `q ≥ 1, n, k` with `2*n ≤ k`):
    `q^n * prod_{j=1}^n (q^k - q^(2n - j)) = |GL_n(F_q)| * q^(n*(n+1)) * [k - n choose n]_q`. -/
theorem cherly_eq14_gl_identity (q n k : Nat) (hq : 1 ≤ q) (hk : 2 * n ≤ k) :
    (q : Int) ^ n * listProd ((List.range n).map (fun j => (q : Int) ^ k - (q : Int) ^ (2 * n - 1 - j)))
    = (glOrder q n : Int) * (q : Int) ^ (n * (n + 1)) * (qbin q (k - n) n : Int) := by
  have hL : listProd ((List.range n).map (fun j => (q : Int) ^ k - (q : Int) ^ (2 * n - 1 - j))) =
      (q : Int) ^ (n * n + n * (n - 1) / 2) * ((q : Int) - 1) ^ n *
        listProd ((List.range n).map (fun j => (qint q (k - 2 * n + 1 + j) : Int))) := by
    have hstep : ∀ m, m ≤ n →
        listProd ((List.range m).map (fun j => (q : Int) ^ k - (q : Int) ^ (2 * n - 1 - j))) =
        (q : Int) ^ (m * (2 * n - 1) - m * (m - 1) / 2) * ((q : Int) - 1) ^ m *
          listProd ((List.range m).map (fun j => (qint q (k - (2 * n - 1 - j)) : Int))) := by
      intro m hm
      induction m with
      | zero => simp [listProd]
      | succ m ihm =>
        have ih := ihm (Nat.le_of_succ_le hm)
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, listProd_append]
        rw [List.map_append, List.map_cons, List.map_nil, listProd_append]
        simp only [listProd, Int.mul_one]
        rw [ih, Int.pow_succ ((q : Int) - 1) m]
        have hfac : (q : Int) ^ k - (q : Int) ^ (2 * n - 1 - m) =
            (q : Int) ^ (2 * n - 1 - m) * ((q : Int) - 1) * (qint q (k - (2 * n - 1 - m)) : Int) := by
          rw [Int.mul_assoc, qint_mul_sub_one, Int.mul_sub, Int.mul_one, ← Int.pow_add]
          have : 2 * n - 1 - m + (k - (2 * n - 1 - m)) = k := by omega
          rw [this]
        rw [hfac]
        have hexp : (m * (2 * n - 1) - m * (m - 1) / 2) + (2 * n - 1 - m) =
            (m + 1) * (2 * n - 1) - (m + 1) * (m + 1 - 1) / 2 := by
          change _ = (m + 1) * (2 * n - 1) - (m + 1) * m / 2
          rw [choose2_succ m, Nat.add_mul, Nat.one_mul]
          have h1 : m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
          have h2 : m * (m - 1) ≤ m * (2 * n - 1) := Nat.mul_le_mul_left m (by omega)
          omega
        calc (q : Int) ^ (m * (2 * n - 1) - m * (m - 1) / 2) * ((q : Int) - 1) ^ m *
              listProd ((List.range m).map (fun j => (qint q (k - (2 * n - 1 - j)) : Int))) *
              ((q : Int) ^ (2 * n - 1 - m) * ((q : Int) - 1) * (qint q (k - (2 * n - 1 - m)) : Int))
            = (q : Int) ^ ((m * (2 * n - 1) - m * (m - 1) / 2) + (2 * n - 1 - m)) *
              (((q : Int) - 1) ^ m * ((q : Int) - 1)) *
              (listProd ((List.range m).map (fun j => (qint q (k - (2 * n - 1 - j)) : Int))) *
                (qint q (k - (2 * n - 1 - m)) : Int)) := by
                rw [Int.pow_add]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = _ := by rw [hexp]
    have hs := hstep n (Nat.le_refl n)
    have hexp_n : n * (2 * n - 1) - n * (n - 1) / 2 = n * n + n * (n - 1) / 2 := by
      have h2 := two_mul_choose2 n
      cases n with
      | zero => simp
      | succ m =>
        have hsub : m + 1 - 1 = m := rfl
        rw [hsub] at h2 ⊢
        have hlin : (m + 1) * (2 * (m + 1) - 1) = (m + 1) * (m + 1) + (m + 1) * m := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
    rw [hexp_n] at hs
    rw [hs]
    congr 1
    apply congrArg listProd
    apply List.map_congr_left
    intro j hj
    have hjl : j < n := List.mem_range.mp hj
    have : k - (2 * n - 1 - j) = k - 2 * n + 1 + j := by omega
    rw [this]
  have hqbin_prod : (qbin q (k - n) n : Int) * (qfact q n : Int) =
      listProd ((List.range n).map (fun j => (qint q (k - 2 * n + 1 + j) : Int))) := by
    have haux : ∀ m, m ≤ n →
        (qbin q (k - n) m : Int) * (qfact q m : Int) =
        listProd ((List.range m).map (fun j => (qint q (k - n - j) : Int))) := by
      intro m hm
      induction m with
      | zero => simp [qbin, qfact, listProd]
      | succ m ihm =>
        have hab := qbin_absorption q (k - n) m
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, listProd_append]
        simp only [listProd, Int.mul_one]
        change (qbin q (k - n) (m + 1) : Int) * ((qfact q m : Int) * (qint q (m + 1) : Int)) = _
        have h1 : (qbin q (k - n) (m + 1) : Int) * ((qfact q m : Int) * (qint q (m + 1) : Int)) =
            (qbin q (k - n) (m + 1) * qint q (m + 1) : Int) * (qfact q m : Int) := by
          simp only [Int.mul_left_comm, Int.mul_comm]
        rw [h1]
        have hab_i : (qbin q (k - n) (m + 1) * qint q (m + 1) : Int) =
            (qbin q (k - n) m : Int) * (qint q (k - n - m) : Int) := by
          exact_mod_cast hab
        rw [hab_i]
        have h2 : (qbin q (k - n) m : Int) * (qint q (k - n - m) : Int) * (qfact q m : Int) =
            (qbin q (k - n) m : Int) * (qfact q m : Int) * (qint q (k - n - m) : Int) := by
          simp only [Int.mul_assoc, Int.mul_comm]
        rw [h2, ihm (Nat.le_of_succ_le hm)]
    rw [haux n (Nat.le_refl n)]
    have hrev_idx : ∀ a b,
        listProd ((List.range b).map (fun j => (qint q (a + (b - 1 - j)) : Int))) =
        listProd ((List.range b).map (fun j => (qint q (a + j) : Int))) := by
      intro a b
      induction b with
      | zero => simp [listProd]
      | succ b ihb =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [listProd]
        have hmap : (List.range b).map ((fun j => (qint q (a + (b + 1 - 1 - j)) : Int)) ∘ Nat.succ) =
            (List.range b).map (fun j => (qint q (a + (b - 1 - j)) : Int)) := by
          apply List.map_congr_left
          intro j hj
          have hjl : j < b := List.mem_range.mp hj
          change (qint q (a + (b + 1 - 1 - (j + 1))) : Int) = (qint q (a + (b - 1 - j)) : Int)
          have : b + 1 - 1 - (j + 1) = b - 1 - j := by omega
          rw [this]
        have h0 : a + (b + 1 - 1 - 0) = a + b := by omega
        rw [h0, hmap, ihb]
        have hR : listProd ((List.range (b + 1)).map (fun j => (qint q (a + j) : Int))) =
            listProd ((List.range b).map (fun j => (qint q (a + j) : Int))) * (qint q (a + b) : Int) := by
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, listProd_append]
          simp [listProd]
        calc (qint q (a + b) : Int) * listProd ((List.range b).map (fun j => (qint q (a + j) : Int)))
            = listProd ((List.range b).map (fun j => (qint q (a + j) : Int))) * (qint q (a + b) : Int) :=
                Int.mul_comm _ _
          _ = listProd ((List.range (b + 1)).map (fun j => (qint q (a + j) : Int))) := hR.symm
          _ = _ := by rw [List.range_succ_eq_map]
    have hmatch : (List.range n).map (fun j => (qint q (k - n - j) : Int)) =
        (List.range n).map (fun j => (qint q ((k - 2 * n + 1) + (n - 1 - j)) : Int)) := by
      apply List.map_congr_left
      intro j hj
      have hjl : j < n := List.mem_range.mp hj
      have : k - n - j = (k - 2 * n + 1) + (n - 1 - j) := by omega
      rw [this]
    rw [hmatch, hrev_idx (k - 2 * n + 1) n]
  rw [hL, glOrder_cast_eq q n hq, glOrderInt_eq_qfact q n, ← hqbin_prod]
  have hexp_all : n + (n * n + n * (n - 1) / 2) = n * (n - 1) / 2 + n * (n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  calc (q : Int) ^ n * ((q : Int) ^ (n * n + n * (n - 1) / 2) * ((q : Int) - 1) ^ n *
          ((qbin q (k - n) n : Int) * (qfact q n : Int)))
      = (q : Int) ^ (n + (n * n + n * (n - 1) / 2)) * ((q : Int) - 1) ^ n *
          (qfact q n : Int) * (qbin q (k - n) n : Int) := by
          rw [Int.pow_add (q : Int) n]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (q : Int) ^ (n * (n - 1) / 2 + n * (n + 1)) * ((q : Int) - 1) ^ n *
          (qfact q n : Int) * (qbin q (k - n) n : Int) := by
          rw [hexp_all]
    _ = _ := by
          rw [Int.pow_add]; simp only [Int.mul_left_comm, Int.mul_comm]

/-- Theorem 4(c) (Corank-1 leading coefficient identity, all `q : Nat`, `n ≥ 1`):
    `[n]_q * (q - 1) * (1 + q + q^2 * [n-1]_q) = (q^n - 1) * [n+1]_q`. -/
theorem cherly_corank1_lead_identity (q n : Nat) (hn : 1 ≤ n) :
    (qint q n : Int) * ((q : Int) - 1) * (1 + (q : Int) + (q : Int) ^ 2 * (qint q (n - 1) : Int))
    = ((q : Int) ^ n - 1) * (qint q (n + 1) : Int) := by
  have h1 : (qint q n : Int) * ((q : Int) - 1) = (q : Int) ^ n - 1 := by
    rw [Int.mul_comm]; exact qint_mul_sub_one q n
  have h2 : 1 + q + q ^ 2 * qint q (n - 1) = qint q (n + 1) := by
    have hsplit : qint q (n + 1) = qint q 2 + q ^ 2 * qint q (n - 1) := by
      rw [qint_add]
      have : 2 + (n - 1) = n + 1 := by omega
      rw [this]
    rw [hsplit]
    simp [qint]
  rw [h1]
  have h2i : (1 + (q : Int) + (q : Int) ^ 2 * (qint q (n - 1) : Int)) = (qint q (n + 1) : Int) := by
    exact_mod_cast h2
  rw [h2i]

/-- Theorem 5(a) (All-q subleading numerator identity, all `q, i : Nat`):
    `[i+1 choose 2]_q = [i]_q + q^2 * [i choose 2]_q`. -/
theorem cherly_subleading_all_q_num (q i : Nat) :
    qbin q (i + 1) 2 = qint q i + q ^ 2 * qbin q i 2 := by
  have h := qbin_pascal_right q i 1
  rw [qbin_one q i] at h
  have h1 : (1 + 1 : Nat) = 2 := rfl
  rw [h1] at h
  rw [Nat.add_comm (q ^ 2 * qbin q i 2)] at h
  exact h

/-- Theorem 5(b) (Cherly Lemma 6.1 / Eq. (6.2) slope `a(i)` at `q = 2`, cleared denominators):
    `3 * [i choose 2]_2 = 2^(2i - 1) - 3 * 2^(i - 1) + 1` for all `i ≥ 2`. -/
theorem cherly_subleading_q2_a (i : Nat) (hi : 2 ≤ i) :
    (3 : Int) * (qbin 2 i 2 : Int) = (2 : Int) ^ (2 * i - 1) - 3 * (2 : Int) ^ (i - 1) + 1 := by
  have hab := qbin_absorption 2 i 1
  have hq2 : qint 2 2 = 3 := by simp [qint]
  rw [hq2, qbin_one 2 i] at hab
  have hab_i : (3 : Int) * (qbin 2 i 2 : Int) = (qint 2 i : Int) * (qint 2 (i - 1) : Int) := by
    have : (qbin 2 i 2 * 3 : Int) = (qint 2 i * qint 2 (i - 1) : Int) := by exact_mod_cast hab
    omega
  have hi1 : (qint 2 i : Int) = (2 : Int) ^ i - 1 := by
    have h := qint_mul_sub_one 2 i
    change ((2 : Int) - 1) * (qint 2 i : Int) = (2 : Int) ^ i - 1 at h
    have h1 : (2 : Int) - 1 = 1 := rfl
    rw [h1, Int.one_mul] at h
    exact h
  have hi2 : (qint 2 (i - 1) : Int) = (2 : Int) ^ (i - 1) - 1 := by
    have h := qint_mul_sub_one 2 (i - 1)
    change ((2 : Int) - 1) * (qint 2 (i - 1) : Int) = (2 : Int) ^ (i - 1) - 1 at h
    have h1 : (2 : Int) - 1 = 1 := rfl
    rw [h1, Int.one_mul] at h
    exact h
  rw [hab_i, hi1, hi2]
  have hpow1 : (2 : Int) ^ i = 2 * (2 : Int) ^ (i - 1) := by
    have : i = (i - 1) + 1 := by omega
    conv => lhs; rw [this, Int.pow_succ, Int.mul_comm]
  have hpow2 : (2 : Int) ^ (2 * i - 1) = 2 * (2 : Int) ^ (i - 1) * (2 : Int) ^ (i - 1) := by
    have : 2 * i - 1 = 1 + (i - 1) + (i - 1) := by omega
    rw [this, Int.pow_add, Int.pow_add, Int.pow_one]
  rw [hpow1, hpow2, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

/-- Theorem 5(b) (Cherly Lemma 6.1 / Eq. (6.2) intercept `b(i)` at `q = 2`, cleared denominators):
    `3 * ([i]_2 - 4 * [i+1 choose 2]_2) = -(2^(2i+3) - 15 * 2^i + 7)` for all `i ≥ 2`. -/
theorem cherly_subleading_q2_b (i : Nat) :
    (3 : Int) * ((qint 2 i : Int) - 4 * (qbin 2 (i + 1) 2 : Int))
    = -((2 : Int) ^ (2 * i + 3) - 15 * (2 : Int) ^ i + 7) := by
  have hab := qbin_absorption 2 (i + 1) 1
  have hq2 : qint 2 2 = 3 := by simp [qint]
  have hsub : i + 1 - 1 = i := rfl
  rw [hq2, qbin_one 2 (i + 1), hsub] at hab
  have h3b : (3 : Int) * (qbin 2 (i + 1) 2 : Int) = (qint 2 (i + 1) : Int) * (qint 2 i : Int) := by
    have : (qbin 2 (i + 1) 2 * 3 : Int) = (qint 2 (i + 1) * qint 2 i : Int) := by exact_mod_cast hab
    omega
  have hi1 : (qint 2 i : Int) = (2 : Int) ^ i - 1 := by
    have h := qint_mul_sub_one 2 i
    change ((2 : Int) - 1) * (qint 2 i : Int) = (2 : Int) ^ i - 1 at h
    have h1 : (2 : Int) - 1 = 1 := rfl
    rw [h1, Int.one_mul] at h
    exact h
  have hi2 : (qint 2 (i + 1) : Int) = 2 * (2 : Int) ^ i - 1 := by
    have h := qint_mul_sub_one 2 (i + 1)
    change ((2 : Int) - 1) * (qint 2 (i + 1) : Int) = (2 : Int) ^ (i + 1) - 1 at h
    have h1 : (2 : Int) - 1 = 1 := rfl
    rw [h1, Int.one_mul, Int.pow_succ, Int.mul_comm ((2 : Int) ^ i) 2] at h
    exact h
  have hpow2 : (2 : Int) ^ (2 * i + 3) = 8 * ((2 : Int) ^ i * (2 : Int) ^ i) := by
    have : 2 * i + 3 = 3 + (i + i) := by omega
    rw [this, Int.pow_add, Int.pow_add]
    have h8 : (2 : Int) ^ 3 = 8 := by decide
    rw [h8]
  rw [Int.mul_sub, show (3 : Int) * (4 * (qbin 2 (i + 1) 2 : Int)) =
      4 * ((3 : Int) * (qbin 2 (i + 1) 2 : Int)) by omega]
  rw [h3b, hi1, hi2, hpow2]
  have hpoly : ∀ t : Int, 3 * (t - 1) - 4 * ((2 * t - 1) * (t - 1)) = -(8 * (t * t) - 15 * t + 7) := by
    intro t
    have : (2 * t - 1) * (t - 1) = 2 * (t * t) - 3 * t + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
      omega
    rw [this]; omega
  exact hpoly ((2 : Int) ^ i)

/-- Finite verified certificates matching Cherly (arXiv:1209.6006) tables and boundary exceptions. -/
theorem cert_gamma_8_n4_k8_q2 :
    glOrder 2 4 * 2 ^ (4 * 5) * qbin 2 4 4 =
      2 ^ 4 * (2 ^ 8 - 2 ^ 7) * (2 ^ 8 - 2 ^ 6) * (2 ^ 8 - 2 ^ 5) * (2 ^ 8 - 2 ^ 4) := by
  decide

theorem cert_gamma_8_n4_k9_q2 :
    glOrder 2 4 * 2 ^ (4 * 5) * qbin 2 5 4 =
      2 ^ 4 * (2 ^ 9 - 2 ^ 7) * (2 ^ 9 - 2 ^ 6) * (2 ^ 9 - 2 ^ 5) * (2 ^ 9 - 2 ^ 4) := by
  decide

theorem cert_c_q2_k7_d4_s3 : cFormula 2 7 4 3 = 6720 := by decide
theorem cert_c_q2_k8_d5_s4 : cFormula 2 8 5 4 = 61440 := by decide
theorem cert_c_q3_k5_d3_s2 : cFormula 3 5 3 2 = 468 := by decide
theorem cert_c_q4_k4_d2_s2 : cFormula 4 4 2 2 = 336 := by decide

theorem cert_boundary_corr_n2_i1_q2 :
    (2 ^ 2 - 1) * (2 ^ 2 - 2) = 6 ∧ 15 - 9 = 6 := by decide

theorem cert_boundary_corr_n3_i2_q2 :
    (2 ^ 3 - 1) * (2 ^ 3 - 2) * (2 ^ 3 - 4) = 168 ∧ 490 - 322 = 168 := by decide

theorem cert_subleading_q2_i8_k9 :
    (((2 ^ 15 - 3 * 2 ^ 7 + 1) * 512) / (3 * 2 ^ 5) : Int)
      - ((2 ^ 19 - 15 * 2 ^ 8 + 7) / 3 : Int) = -765 := by
  decide

end CherlyPersymmetric
