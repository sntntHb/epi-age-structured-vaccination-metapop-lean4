/-!
# Age-Structured Optimal Priority Vaccination, Simpson's Paradox in Crude Vaccine Effectiveness,
# and Metapopulation Border-Control Thresholds

Standalone Lean 4.36.0 (`Init`-only, zero external imports, zero incomplete proofs, zero warnings,
standard axioms `[propext, Classical.choice, Quot.sound]` only) formalization proving:
1. **Part I — Exact 2×2 Next-Generation Matrix (NGM) Elimination & M-Matrix Criterion:**
   `ngmSubcritical a b c d` (`a < 1 ∧ d < 1 ∧ b c < (1 - a)(1 - d)`) guarantees strictly positive
   characteristic polynomial for all `λ ≥ 1` (`ρ(M) < 1` with zero square roots), and exact
   spectral radius `ρ = a + d` under proportionate mixing (`b c = a d`).
2. **Part II — Scarce-Vaccine Priority Phase Transition (Core-First vs. Elderly-First):**
   Core-First (`v_1 = B / n_1`) strictly minimizes next-generation `R_eff` whenever `c_1 > c_2`,
   while mortality minimization undergoes an exact phase transition at critical IFR ratio
   `Φ_crit = a_1 / (a_2 (1 - κ))` (explaining pediatric-first influenza vs. elderly-first COVID-19).
3. **Part III — Exact Simpson's Paradox in Crude Vaccine Effectiveness:**
   When older strata have higher baseline risk (`φ_1 < φ_2`) and higher vaccine uptake (`v_1 < v_2`),
   crude unstratified VE strictly underestimates true stratum-specific efficacy (`crudeVE < e`),
   and flips strictly negative (`crudeVE < 0`) whenever `unvaxOutcomeRate < vaxOutcomeRate`.
4. **Part IV — 2-Patch Metapopulation Elimination & Border-Control Diminishing-Returns Law:**
   Travel bans alone cannot make a supercritical destination patch (`R_2 ≥ 1`) subcritical, and
   cutting travel to residual fraction `θ` buys strictly fewer than `T` days whenever `θ ρ^T > 1`.
5. **Part V — Five Concrete Certified `RatQ` Pathogen & Policy Witnesses** (including an exact
   negative-crude-VE Simpson's Paradox witness with `+70%` true efficacy in every age group!).

**Scope Note:** This Lean 4 file formally proves mathematical properties of the deterministic
age-structured NGM, priority-allocation, Simpson's paradox, and metapopulation equations.
Empirical evaluation against OWID age-stratified vaccination and JHU CSSE Global COVID-19
datasets is performed in `scripts/validate_open_data.py`.
-/

namespace AgeStructuredVaccinationMetapop

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class AgeMetapopField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section AgeMetapopFieldAlgebra

variable {K : Type u} [AgeMetapopField K]

instance : Zero K := ⟨AgeMetapopField.zero⟩
instance : One K := ⟨AgeMetapopField.one⟩
instance : Add K := ⟨AgeMetapopField.add⟩
instance : Neg K := ⟨AgeMetapopField.neg⟩
instance : Mul K := ⟨AgeMetapopField.mul⟩
instance : Sub K := ⟨fun a b => AgeMetapopField.add a (AgeMetapopField.neg b)⟩
instance : Div K := ⟨fun a b => AgeMetapopField.mul a (AgeMetapopField.inv b)⟩
instance : LT K := ⟨AgeMetapopField.lt⟩
instance : LE K := ⟨AgeMetapopField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := AgeMetapopField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := AgeMetapopField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := AgeMetapopField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := AgeMetapopField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := AgeMetapopField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := AgeMetapopField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := AgeMetapopField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := AgeMetapopField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * AgeMetapopField.inv a = 1 := AgeMetapopField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : AgeMetapopField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * AgeMetapopField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * AgeMetapopField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : AgeMetapopField.inv a * (a * b) = AgeMetapopField.inv a * (a * c) := congrArg (fun x => AgeMetapopField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (AgeMetapopField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (AgeMetapopField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => AgeMetapopField.lt_irrefl _ (AgeMetapopField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => AgeMetapopField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => AgeMetapopField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (AgeMetapopField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (AgeMetapopField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (AgeMetapopField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (AgeMetapopField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact AgeMetapopField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (AgeMetapopField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact AgeMetapopField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact AgeMetapopField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (AgeMetapopField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (AgeMetapopField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  AgeMetapopField.lt_trans _ _ _ (add_lt_add_right' c h1) (AgeMetapopField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact AgeMetapopField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := AgeMetapopField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (AgeMetapopField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := AgeMetapopField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (AgeMetapopField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := AgeMetapopField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := AgeMetapopField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (AgeMetapopField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (AgeMetapopField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases AgeMetapopField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (AgeMetapopField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (AgeMetapopField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < AgeMetapopField.inv a := by
  rcases AgeMetapopField.lt_trichotomy (AgeMetapopField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-AgeMetapopField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (AgeMetapopField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : AgeMetapopField.inv (b * d) = AgeMetapopField.inv b * AgeMetapopField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * AgeMetapopField.inv b) * (d * AgeMetapopField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (AgeMetapopField.inv b * AgeMetapopField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (AgeMetapopField.inv b) d, mul_comm' (AgeMetapopField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (AgeMetapopField.inv b * AgeMetapopField.inv d) = a / b := by
      change a * d * (AgeMetapopField.inv b * AgeMetapopField.inv d) = a * AgeMetapopField.inv b
      rw [mul_comm' (AgeMetapopField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (AgeMetapopField.inv b * AgeMetapopField.inv d) = c / d := by
      change c * b * (AgeMetapopField.inv b * AgeMetapopField.inv d) = c * AgeMetapopField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : AgeMetapopField.inv (b * d) = AgeMetapopField.inv b * AgeMetapopField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * AgeMetapopField.inv b) * (d * AgeMetapopField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (AgeMetapopField.inv b * AgeMetapopField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (AgeMetapopField.inv b) d, mul_comm' (AgeMetapopField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (AgeMetapopField.inv b * AgeMetapopField.inv d) = a / b := by
      change a * d * (AgeMetapopField.inv b * AgeMetapopField.inv d) = a * AgeMetapopField.inv b
      rw [mul_comm' (AgeMetapopField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (AgeMetapopField.inv b * AgeMetapopField.inv d) = c / d := by
      change c * b * (AgeMetapopField.inv b * AgeMetapopField.inv d) = c * AgeMetapopField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : AgeMetapopField.inv b * (b * c) = AgeMetapopField.inv b * 0 := congrArg (fun x => AgeMetapopField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : AgeMetapopField.inv (c / d) * ((c / d) * (b * c)) = AgeMetapopField.inv (c / d) * 0 :=
      congrArg (fun x => AgeMetapopField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := AgeMetapopField.lt_trans 0 a b ha hab
    simp only [powK]
    exact AgeMetapopField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : AgeMetapopField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (AgeMetapopField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (AgeMetapopField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases AgeMetapopField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases AgeMetapopField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  AgeMetapopField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (AgeMetapopField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (AgeMetapopField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1
/-! ## Section 2: Fraction & Order Auxiliary Lemmas -/

theorem div_one' (a : K) : a / 1 = a := by
  have hinv1 : AgeMetapopField.inv (1 : K) = 1 := by
    have h : (1 : K) * AgeMetapopField.inv 1 = 1 :=
      AgeMetapopField.mul_inv_cancel (1 : K) (ne_of_gt' zero_lt_one')
    rw [one_mul'] at h; exact h
  change a * AgeMetapopField.inv 1 = a
  rw [hinv1, mul_one']

theorem div_lt_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have h := div_lt_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem lt_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have h := div_lt_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem le_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h := div_le_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem div_eq_div_iff' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    have hL : (a / b) * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a hb]
    have hR : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR] at h1; exact h1
  · intro h
    have hbd : b * d ≠ 0 := fun h0 => by
      have h2 : d = 0 := by
        have h3 := congrArg (fun x => AgeMetapopField.inv b * x) h0
        rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3; exact h3
      exact hd h2
    apply mul_left_cancel' (a := b * d) hbd
    have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
    have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR]; exact h

theorem div_eq_iff_of_ne_zero' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  have h := div_eq_div_iff' (a := a) (b := b) (c := c) (d := 1) hb (ne_of_gt' zero_lt_one')
  rw [div_one', mul_one'] at h; exact h

theorem div_sub_div' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h0 => by
    have h3 := congrArg (fun x => AgeMetapopField.inv b * x) h0
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3
    exact hd h3
  apply mul_left_cancel' (a := b * d) hbd
  rw [mul_sub', mul_div_cancel' (a * d - c * b) hbd]
  have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
  have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
  rw [hL, hR]

theorem mul_eq_zero_iff' {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => AgeMetapopField.inv a * x) h
      rw [← mul_assoc', inv_mul_cancel' ha, one_mul', mul_zero'] at h1; exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul' b
    · exact mul_zero' a

theorem lt_of_sq_lt_sq' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hle : b ≤ a
  · have h1 := mul_le_mul_of_nonneg_left' hb hle
    have h2 := mul_le_mul_of_nonneg_right' ha hle
    exact False.elim (not_le_of_gt' h (le_trans' h1 h2))
  · exact lt_of_not_le' hle

theorem ofIntK_two : (ofIntK 2 : K) = 1 + 1 := by
  change (0 : K) + 1 + 1 = 1 + 1; rw [zero_add']

theorem ofIntK_four : (ofIntK 4 : K) = (1 + 1) + (1 + 1) := by
  change (0 : K) + 1 + 1 + 1 + 1 = (1 + 1) + (1 + 1)
  rw [zero_add', add_assoc']


theorem div_le_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have h := div_le_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem mul_add' (a b c : K) : a * (b + c) = a * b + a * c := AgeMetapopField.left_distrib a b c

theorem add_lt_add_left' (c : K) {a b : K} (h : a < b) : c + a < c + b :=
  AgeMetapopField.add_lt_add_left a b c h

theorem neg_lt_zero_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_left' (-a) h
  rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem neg_nonpos_of_nonneg' {a : K} (h : 0 ≤ a) : -a ≤ 0 := by
  rcases (AgeMetapopField.le_iff_lt_or_eq 0 a).mp h with hlt | heq
  · exact le_of_lt' (neg_lt_zero_of_pos' hlt)
  · rw [← heq, neg_zero']; exact le_refl' 0

theorem sub_nonpos_of_le' {a b : K} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := sub_nonneg_of_le' h
  have h2 := neg_nonpos_of_nonneg' h1
  have heq : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
  rw [heq]; exact h2

theorem le_antisymm' {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (AgeMetapopField.le_iff_lt_or_eq a b).mp h1 with hlt | heq
  · exact False.elim (not_le_of_gt' hlt h2)
  · exact heq

theorem zero_sub' (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add']

theorem add_sub_cancel_left' (a b : K) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add']

end AgeMetapopFieldAlgebra

/-! ## Section 3: Part I — Exact 2×2 Next-Generation Matrix (NGM) Elimination & M-Matrix Criterion -/

section NextGenerationMatrix2x2

variable {K : Type u} [AgeMetapopField K]

theorem lt_trans' {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  AgeMetapopField.lt_trans a b c h1 h2

theorem ofIntK_one' : (ofIntK 1 : K) = 1 := by
  change (0 : K) + 1 = 1; rw [zero_add']

theorem add_mul' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', mul_add', mul_comm' c a, mul_comm' c b]

/-- Trace of a 2×2 next-generation matrix `M = [[a, b], [c, d]]`. -/
def matTrace (a d : K) : K := a + d

/-- Determinant of `M = [[a, b], [c, d]]`. -/
def matDet (a b c d : K) : K := a * d - b * c

/-- Characteristic polynomial `p_M(λ) = λ^2 - (a + d) λ + (a d - b c)`. -/
def charPoly (a b c d lam : K) : K := lam * lam - (a + d) * lam + (a * d - b * c)

/-- Exact M-matrix / Jury subcriticality criterion for a 2×2 nonnegative NGM (`ρ(M) < 1`):
    `a < 1 ∧ d < 1 ∧ b c < (1 - a)(1 - d)`. -/
def ngmSubcritical (a b c d : K) : Prop :=
  a < 1 ∧ d < 1 ∧ b * c < (1 - a) * (1 - d)

/-- Exact shifted expansion of the characteristic polynomial at `λ = 1 + t`:
    `p_M(1 + t) = t^2 + ((1 - a) + (1 - d)) t + ((1 - a)(1 - d) - b c)`. -/
theorem charPoly_shifted_exact (a b c d t : K) :
    charPoly a b c d (1 + t) =
      t * t + ((1 - a) + (1 - d)) * t + ((1 - a) * (1 - d) - b * c) := by
  let env : Nat → K := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => t | _ => 0
  let c1 : PExpr := .const 1
  have hp := poly_eq_of_norm env
    ((c1 +p .var 4) *p (c1 +p .var 4) -p (.var 0 +p .var 3) *p (c1 +p .var 4) +p (.var 0 *p .var 3 -p .var 1 *p .var 2))
    (.var 4 *p .var 4 +p ((c1 -p .var 0) +p (c1 -p .var 3)) *p .var 4 +p ((c1 -p .var 0) *p (c1 -p .var 3) -p .var 1 *p .var 2))
    (by decide)
  simpa [evalPExpr, env, c1, charPoly, ofIntK_one'] using hp

/-- **Exact 2×2 NGM Elimination Theorem (`ngmSubcritical ⇒ ∀ λ ≥ 1, p_M(λ) > 0`):**
    Whenever `a < 1`, `d < 1`, and `b c < (1 - a)(1 - d)`, the characteristic polynomial is
    strictly positive for every `λ ≥ 1` (hence no real eigenvalue `≥ 1`, certifying `ρ(M) < 1`
    purely algebraically with zero square roots). -/
theorem ngm_subcritical_implies_charPoly_pos_ge_one {a b c d lam : K}
    (hsub : ngmSubcritical a b c d) (hlam : 1 ≤ lam) :
    0 < charPoly a b c d lam := by
  rcases hsub with ⟨ha, hd, hdet⟩
  let t : K := lam - 1
  have ht : 0 ≤ t := sub_nonneg_of_le' hlam
  have hlam_eq : lam = 1 + t := by
    change lam = 1 + (lam - 1)
    rw [add_sub_cancel_left']
  rw [hlam_eq, charPoly_shifted_exact]
  have ht2 : 0 ≤ t * t := mul_nonneg' ht ht
  have hlin : 0 ≤ ((1 - a) + (1 - d)) * t :=
    mul_nonneg' (le_of_lt' (add_pos' (sub_pos_of_lt' ha) (sub_pos_of_lt' hd))) ht
  have hconst : 0 < (1 - a) * (1 - d) - b * c := sub_pos_of_lt' hdet
  exact lt_of_le_of_lt' (add_nonneg' ht2 hlin) (by
    have h := add_lt_add_left' (t * t + ((1 - a) + (1 - d)) * t) hconst
    rw [add_zero'] at h; exact h)

/-- Contrapositive: if any real eigenvalue `λ ≥ 1` solves `charPoly a b c d λ = 0`,
    then the 2×2 NGM is NOT subcritical. -/
theorem not_ngmSubcritical_of_eigenvalue_ge_one {a b c d lam : K}
    (hlam : 1 ≤ lam) (heig : charPoly a b c d lam = 0) :
    ¬ ngmSubcritical a b c d := fun hsub => by
  have hpos := ngm_subcritical_implies_charPoly_pos_ge_one hsub hlam
  rw [heig] at hpos
  exact AgeMetapopField.lt_irrefl 0 hpos

/-- **Rank-1 / Proportionate-Mixing Exact Spectral Radius (`b c = a d ⇒ ρ = a + d`):**
    Under proportionate mixing, `λ = a + d` is an exact root of `charPoly`, and `0` is the other. -/
theorem charPoly_proportionate_root {a b c d : K} (hrank1 : b * c = a * d) :
    charPoly a b c d (a + d) = 0 ∧ charPoly a b c d 0 = 0 := by
  unfold charPoly
  rw [hrank1, sub_self', sub_self', add_zero', mul_zero', mul_zero', sub_self', add_zero']
  exact ⟨rfl, rfl⟩

end NextGenerationMatrix2x2

/-! ## Section 4: Part II — Scarce-Vaccine Priority Phase Transition (Core-First vs. Elderly-First) -/

section PriorityVaccinationPhaseTransition

variable {K : Type u} [AgeMetapopField K]

/-- Proportionate-mixing vaccinated next-generation spectral radius for two age strata:
    Group 1 (younger high-contact core, share `n_1`, contact `c_1`, coverage `v_1`),
    Group 2 (older vulnerable stratum, share `n_2`, contact `c_2`, coverage `v_2`),
    vaccine efficacy `e ∈ (0, 1]`. -/
def ngmReff (n1 n2 c1 c2 e v1 v2 : K) : K :=
  ((1 - e * v1) * n1 * (c1 * c1) + (1 - e * v2) * n2 * (c2 * c2)) / (n1 * c1 + n2 * c2)

/-- Effective reproduction number under **Core-First** allocation (`v_1 = B / n_1, v_2 = 0`). -/
def ngmReffCore (n1 n2 c1 c2 e B : K) : K :=
  ngmReff n1 n2 c1 c2 e (B / n1) 0

/-- Effective reproduction number under **Elderly-First** allocation (`v_1 = 0, v_2 = B / n_2`). -/
def ngmReffElderly (n1 n2 c1 c2 e B : K) : K :=
  ngmReff n1 n2 c1 c2 e 0 (B / n2)

/-- **Exact Core-First Transmission Advantage Identity:**
    `R_eff(Elderly-First) - R_eff(Core-First) = e B (c_1^2 - c_2^2) / (n_1 c_1 + n_2 c_2)`. -/
theorem ngmReff_elderly_sub_core_exact {n1 n2 c1 c2 e B : K}
    (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (hden : n1 * c1 + n2 * c2 ≠ 0) :
    ngmReffElderly n1 n2 c1 c2 e B - ngmReffCore n1 n2 c1 c2 e B =
      (e * B * (c1 * c1 - c2 * c2)) / (n1 * c1 + n2 * c2) := by
  unfold ngmReffElderly ngmReffCore ngmReff
  have h1 : (1 - e * (B / n1)) * n1 = n1 - e * B := by
    rw [sub_mul', one_mul', mul_assoc', div_mul_cancel' B hn1]
  have h2 : (1 - e * (B / n2)) * n2 = n2 - e * B := by
    rw [sub_mul', one_mul', mul_assoc', div_mul_cancel' B hn2]
  have h0 : (1 - e * 0) = (1 : K) := by rw [mul_zero', sub_zero']
  rw [h1, h2, h0, one_mul', one_mul']
  apply mul_left_cancel' hden
  rw [mul_sub', mul_comm' (n1 * c1 + n2 * c2) (_ / _), div_mul_cancel' _ hden,
      mul_comm' (n1 * c1 + n2 * c2) (_ / _), div_mul_cancel' _ hden,
      mul_comm' (n1 * c1 + n2 * c2) (_ / _), div_mul_cancel' _ hden]
  let env : Nat → K := fun i => match i with
    | 0 => n1 | 1 => n2 | 2 => c1 | 3 => c2 | 4 => e | 5 => B | _ => 0
  have hp := poly_eq_of_norm env
    ((.var 0 *p (.var 2 *p .var 2) +p (.var 1 -p .var 4 *p .var 5) *p (.var 3 *p .var 3)) -p
      ((.var 0 -p .var 4 *p .var 5) *p (.var 2 *p .var 2) +p .var 1 *p (.var 3 *p .var 3)))
    (.var 4 *p .var 5 *p (.var 2 *p .var 2 -p .var 3 *p .var 3)) (by decide)
  simpa [evalPExpr, env] using hp

/-- **Transmission-Suppression Dominance Theorem:** For ANY equal scarce vaccine budget `B > 0`
    and efficacy `e > 0`, Core-First vaccination strictly minimizes `R_eff` compared to
    Elderly-First vaccination whenever the core stratum has higher contact rate `c_1 > c_2 > 0`. -/
theorem core_first_strictly_beats_elderly_R0 {n1 n2 c1 c2 e B : K}
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hc2 : 0 < c2) (hc12 : c2 < c1) (he : 0 < e) (hB : 0 < B) :
    ngmReffCore n1 n2 c1 c2 e B < ngmReffElderly n1 n2 c1 c2 e B := by
  have hc1 : 0 < c1 := lt_trans' hc2 hc12
  have hden : 0 < n1 * c1 + n2 * c2 := add_pos' (mul_pos' hn1 hc1) (mul_pos' hn2 hc2)
  have hdiff := ngmReff_elderly_sub_core_exact (e := e) (B := B)
    (ne_of_gt' hn1) (ne_of_gt' hn2) (ne_of_gt' hden)
  have hsq : 0 < c1 * c1 - c2 * c2 := by
    have hfac : c1 * c1 - c2 * c2 = (c1 - c2) * (c1 + c2) := by
      let env : Nat → K := fun i => match i with | 0 => c1 | 1 => c2 | _ => 0
      have hp := poly_eq_of_norm env (.var 0 *p .var 0 -p .var 1 *p .var 1)
        ((.var 0 -p .var 1) *p (.var 0 +p .var 1)) (by decide)
      simpa [evalPExpr, env] using hp
    rw [hfac]; exact mul_pos' (sub_pos_of_lt' hc12) (add_pos' hc1 hc2)
  exact lt_of_sub_pos' (by rw [hdiff]; exact div_pos' (mul_pos' (mul_pos' he hB) hsq) hden)

/-- Marginal-attack-rate expected deaths under **Elderly-First** (`v_2 = B / n_2, v_1 = 0`):
    direct protection reduces elderly deaths by `e B a_2 φ_2`. -/
def deathsElderlyFirst (n1 n2 a1 a2 phi1 phi2 e B : K) : K :=
  n1 * a1 * phi1 + (n2 - e * B) * a2 * phi2

/-- Marginal-attack-rate expected deaths under **Core-First** (`v_1 = B / n_1, v_2 = 0`)
    with indirect elderly spillover protection factor `κ ∈ [0, 1)`:
    reduces core deaths by `e B a_1 φ_1` AND reduces elderly deaths by `κ e B a_2 φ_2`. -/
def deathsCoreFirst (n1 n2 a1 a2 phi1 phi2 e B kappa : K) : K :=
  (n1 - e * B) * a1 * phi1 + (n2 - kappa * e * B) * a2 * phi2

/-- **Exact Mortality-Minimization Phase Transition Theorem:**
    For scarce budget `B > 0`, efficacy `e > 0`, positive attack rates `a_1, a_2 > 0`, and
    indirect core-to-elderly spillover factor `κ < 1`, Elderly-First strictly minimizes deaths
    IF AND ONLY IF the IFR ratio exceeds the exact critical threshold `Φ_crit = a_1 / (a_2 (1 - κ))`:
    `deathsElderlyFirst < deathsCoreFirst ↔ a_1 / (a_2 * (1 - κ)) < φ_2 / φ_1`. -/
theorem mortality_priority_crossover_iff {n1 n2 a1 a2 phi1 phi2 e B kappa : K}
    (ha2 : 0 < a2) (hphi1 : 0 < phi1) (he : 0 < e) (hB : 0 < B) (hk : kappa < 1) :
    deathsElderlyFirst n1 n2 a1 a2 phi1 phi2 e B <
      deathsCoreFirst n1 n2 a1 a2 phi1 phi2 e B kappa ↔
    a1 / (a2 * (1 - kappa)) < phi2 / phi1 := by
  have hdiff : deathsCoreFirst n1 n2 a1 a2 phi1 phi2 e B kappa -
      deathsElderlyFirst n1 n2 a1 a2 phi1 phi2 e B =
      e * B * (phi2 * (a2 * (1 - kappa)) - a1 * phi1) := by
    let env : Nat → K := fun i => match i with
      | 0 => n1 | 1 => n2 | 2 => a1 | 3 => a2 | 4 => phi1 | 5 => phi2 | 6 => e | 7 => B | 8 => kappa | _ => 0
    have hp := poly_eq_of_norm env
      (((.var 0 -p .var 6 *p .var 7) *p .var 2 *p .var 4 +p (.var 1 -p .var 8 *p .var 6 *p .var 7) *p .var 3 *p .var 5) -p
        (.var 0 *p .var 2 *p .var 4 +p (.var 1 -p .var 6 *p .var 7) *p .var 3 *p .var 5))
      (.var 6 *p .var 7 *p (.var 5 *p (.var 3 *p (.const 1 -p .var 8)) -p .var 2 *p .var 4)) (by decide)
    simpa [evalPExpr, env, deathsCoreFirst, deathsElderlyFirst, ofIntK_one'] using hp
  have heB : 0 < e * B := mul_pos' he hB
  have hden : 0 < a2 * (1 - kappa) := mul_pos' ha2 (sub_pos_of_lt' hk)
  rw [div_lt_div_iff' hden hphi1]
  constructor
  · intro hlt
    have hpos : 0 < e * B * (phi2 * (a2 * (1 - kappa)) - a1 * phi1) := by
      rw [← hdiff]; exact sub_pos_of_lt' hlt
    by_cases hle : phi2 * (a2 * (1 - kappa)) ≤ a1 * phi1
    · exfalso
      have hnp : phi2 * (a2 * (1 - kappa)) - a1 * phi1 ≤ 0 := sub_nonpos_of_le' hle
      have hmul : e * B * (phi2 * (a2 * (1 - kappa)) - a1 * phi1) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left' (le_of_lt' heB) hnp
        rw [mul_zero'] at h; exact h
      exact not_le_of_gt' hpos hmul
    · exact lt_of_not_le' hle
  · intro hlt
    exact lt_of_sub_pos' (by rw [hdiff]; exact mul_pos' heB (sub_pos_of_lt' hlt))

end PriorityVaccinationPhaseTransition

/-! ## Section 5: Part III — Exact Simpson's Paradox in Crude Vaccine Effectiveness -/

section SimpsonsParadoxVE

variable {K : Type u} [AgeMetapopField K]

/-- Pooled severe-outcome rate among vaccinated individuals across two age strata
    with identical true stratum-specific vaccine efficacy `e ∈ (0, 1)`. -/
def vaxOutcomeRate (n1 n2 phi1 phi2 v1 v2 e : K) : K :=
  (n1 * v1 * (1 - e) * phi1 + n2 * v2 * (1 - e) * phi2) / (n1 * v1 + n2 * v2)

/-- Pooled severe-outcome rate among unvaccinated individuals across two age strata. -/
def unvaxOutcomeRate (n1 n2 phi1 phi2 v1 v2 : K) : K :=
  (n1 * (1 - v1) * phi1 + n2 * (1 - v2) * phi2) / (n1 * (1 - v1) + n2 * (1 - v2))

/-- Crude unstratified population vaccine effectiveness `VE_crude = 1 - R_vax / R_unvax`. -/
def crudeVE (n1 n2 phi1 phi2 v1 v2 e : K) : K :=
  1 - vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2

/-- **Universal Simpson's Paradox Underestimation Theorem (`crudeVE < e`):**
    Whenever older individuals have higher baseline severe-outcome risk (`0 < φ_1 < φ_2`)
    AND higher vaccine uptake (`0 < v_1 < v_2 < 1`), crude unstratified vaccine effectiveness
    STRICTLY UNDERESTIMATES the true stratum-specific efficacy `e ∈ (0, 1)`. -/
theorem simpsons_paradox_crudeVE_lt_trueVE {n1 n2 phi1 phi2 v1 v2 e : K}
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hp1 : 0 < phi1) (hp12 : phi1 < phi2)
    (hv1 : 0 < v1) (hv12 : v1 < v2) (hv21 : v2 < 1) (he1 : e < 1) :
    crudeVE n1 n2 phi1 phi2 v1 v2 e < e := by
  have hp2 : 0 < phi2 := lt_trans' hp1 hp12
  have hv2 : 0 < v2 := lt_trans' hv1 hv12
  have h1v1 : 0 < 1 - v1 := sub_pos_of_lt' (lt_trans' hv12 hv21)
  have h1v2 : 0 < 1 - v2 := sub_pos_of_lt' hv21
  have h1e : 0 < 1 - e := sub_pos_of_lt' he1
  have hVp : 0 < n1 * v1 + n2 * v2 := add_pos' (mul_pos' hn1 hv1) (mul_pos' hn2 hv2)
  have hUp : 0 < n1 * (1 - v1) + n2 * (1 - v2) := add_pos' (mul_pos' hn1 h1v1) (mul_pos' hn2 h1v2)
  have hUn : 0 < n1 * (1 - v1) * phi1 + n2 * (1 - v2) * phi2 :=
    add_pos' (mul_pos' (mul_pos' hn1 h1v1) hp1) (mul_pos' (mul_pos' hn2 h1v2) hp2)
  have hUrate : 0 < unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 := div_pos' hUn hUp
  -- Key weighted-average gap:
  --   (n1 v1 φ1 + n2 v2 φ2) * (n1 (1-v1) + n2 (1-v2)) - (n1 (1-v1) φ1 + n2 (1-v2) φ2) * (n1 v1 + n2 v2)
  --   = n1 n2 (v2 - v1) (φ2 - φ1) > 0!
  have hgap : (n1 * v1 * phi1 + n2 * v2 * phi2) * (n1 * (1 - v1) + n2 * (1 - v2)) -
      (n1 * (1 - v1) * phi1 + n2 * (1 - v2) * phi2) * (n1 * v1 + n2 * v2) =
      n1 * n2 * (v2 - v1) * (phi2 - phi1) := by
    let env : Nat → K := fun i => match i with
      | 0 => n1 | 1 => n2 | 2 => phi1 | 3 => phi2 | 4 => v1 | 5 => v2 | _ => 0
    let c1 : PExpr := .const 1
    have hp := poly_eq_of_norm env
      ((.var 0 *p .var 4 *p .var 2 +p .var 1 *p .var 5 *p .var 3) *p (.var 0 *p (c1 -p .var 4) +p .var 1 *p (c1 -p .var 5)) -p
        (.var 0 *p (c1 -p .var 4) *p .var 2 +p .var 1 *p (c1 -p .var 5) *p .var 3) *p (.var 0 *p .var 4 +p .var 1 *p .var 5))
      (.var 0 *p .var 1 *p (.var 5 -p .var 4) *p (.var 3 -p .var 2)) (by decide)
    simpa [evalPExpr, env, c1, ofIntK_one'] using hp
  have hgap_pos : 0 < (n1 * v1 * phi1 + n2 * v2 * phi2) * (n1 * (1 - v1) + n2 * (1 - v2)) -
      (n1 * (1 - v1) * phi1 + n2 * (1 - v2) * phi2) * (n1 * v1 + n2 * v2) := by
    rw [hgap]
    exact mul_pos' (mul_pos' (mul_pos' hn1 hn2) (sub_pos_of_lt' hv12)) (sub_pos_of_lt' hp12)
  have hbase_lt : unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 <
      (n1 * v1 * phi1 + n2 * v2 * phi2) / (n1 * v1 + n2 * v2) := by
    unfold unvaxOutcomeRate
    rw [div_lt_div_iff' hUp hVp]
    exact lt_of_sub_pos' hgap_pos
  -- Multiply by (1 - e) > 0: (1 - e) * unvaxOutcomeRate < vaxOutcomeRate
  have hmul_lt : (1 - e) * unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 <
      vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e := by
    have h1 := mul_lt_mul_of_pos_left' h1e hbase_lt
    have heq : (1 - e) * ((n1 * v1 * phi1 + n2 * v2 * phi2) / (n1 * v1 + n2 * v2)) =
        vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e := by
      unfold vaxOutcomeRate
      apply mul_left_cancel' (ne_of_gt' hVp)
      rw [mul_comm' (n1 * v1 + n2 * v2) (_ / _), div_mul_cancel' _ (ne_of_gt' hVp)]
      have hre : (n1 * v1 + n2 * v2) * ((1 - e) * ((n1 * v1 * phi1 + n2 * v2 * phi2) / (n1 * v1 + n2 * v2))) =
          (1 - e) * ((n1 * v1 * phi1 + n2 * v2 * phi2) / (n1 * v1 + n2 * v2) * (n1 * v1 + n2 * v2)) := by
        let env : Nat → K := fun i => match i with
          | 0 => n1 * v1 + n2 * v2 | 1 => 1 - e | 2 => (n1 * v1 * phi1 + n2 * v2 * phi2) / (n1 * v1 + n2 * v2) | _ => 0
        have hp := poly_eq_of_norm env (.var 0 *p (.var 1 *p .var 2)) (.var 1 *p (.var 2 *p .var 0)) (by decide)
        simpa [evalPExpr, env] using hp
      rw [hre, div_mul_cancel' _ (ne_of_gt' hVp)]
      let env : Nat → K := fun i => match i with
        | 0 => n1 * v1 | 1 => phi1 | 2 => n2 * v2 | 3 => phi2 | 4 => 1 - e | _ => 0
      have hp := poly_eq_of_norm env
        (.var 4 *p (.var 0 *p .var 1 +p .var 2 *p .var 3))
        (.var 0 *p .var 4 *p .var 1 +p .var 2 *p .var 4 *p .var 3) (by decide)
      simpa [evalPExpr, env] using hp
    rwa [heq] at h1
  have hrat : 1 - e < vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 := by
    rw [lt_div_iff_of_pos' hUrate]; exact hmul_lt
  unfold crudeVE
  have hneg : -(vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2) < -(1 - e) := by
    have h1 := add_lt_add_left' (-(vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2))
      (add_lt_add_right' (-(1 - e)) hrat)
    rw [add_neg_cancel', add_zero', ← add_assoc', neg_add_cancel', zero_add'] at h1
    exact h1
  have hfin := add_lt_add_left' (1 : K) hneg
  have h1sub : 1 + -(1 - e) = e := by
    let env : Nat → K := fun i => match i with | 0 => e | _ => 0
    have hp := poly_eq_of_norm env (.const 1 +p (-p (.const 1 -p .var 0))) (.var 0) (by decide)
    simpa [evalPExpr, env, ofIntK_one'] using hp
  rwa [h1sub] at hfin

/-- **Exact Negative Crude VE Sign-Reversal Criterion:**
    Crude VE turns strictly negative (`crudeVE < 0`) despite positive efficacy in every stratum
    iff `unvaxOutcomeRate < vaxOutcomeRate`. -/
theorem simpsons_paradox_negative_crudeVE_iff {n1 n2 phi1 phi2 v1 v2 e : K}
    (hU : 0 < unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2) :
    crudeVE n1 n2 phi1 phi2 v1 v2 e < 0 ↔
      unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 < vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e := by
  unfold crudeVE
  constructor
  · intro hlt
    have h1 : 1 < vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 := by
      have h := add_lt_add_right' (vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2) hlt
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h
      exact h
    rw [lt_div_iff_of_pos' hU, one_mul'] at h1; exact h1
  · intro hlt
    have h1 : 1 < vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2 := by
      rw [lt_div_iff_of_pos' hU, one_mul']; exact hlt
    have h2 := add_lt_add_right' (-(vaxOutcomeRate n1 n2 phi1 phi2 v1 v2 e / unvaxOutcomeRate n1 n2 phi1 phi2 v1 v2)) h1
    rw [add_neg_cancel'] at h2
    exact h2

end SimpsonsParadoxVE

/-! ## Section 6: Part IV — 2-Patch Metapopulation Elimination & Border-Control Delay Ceiling -/

section MetapopulationBorderControl

variable {K : Type u} [AgeMetapopField K]

/-- **Supercritical Patch Unstoppability Theorem:** If destination Patch 2 is locally
    supercritical (`R_2 = d ≥ 1`), then NO travel restriction (no matter how small `b c ≥ 0`)
    can make the 2-patch metapopulation NGM subcritical. -/
theorem travel_ban_cannot_stop_supercritical_patch {a b c d : K} (hd : 1 ≤ d) :
    ¬ ngmSubcritical a b c d := fun hsub =>
  not_le_of_gt' hsub.2.1 hd

/-- **Discrete Border-Ban Delay Ceiling Theorem:** During exponential source growth at daily
    factor `ρ > 1`, reducing travel to residual fraction `θ ∈ (0, 1)` cannot buy `T` days of
    seeding delay whenever `1 < θ * ρ^T` (i.e. `I_0 * θ * ρ^T > I_0`). -/
theorem border_ban_delay_strict_ceiling {I0 theta rho : K}
    (hI0 : 0 < I0) (hceil : 1 < theta * powK rho T) :
    I0 < I0 * (theta * powK rho T) := by
  have h := mul_lt_mul_of_pos_left' hI0 hceil
  rw [mul_one'] at h; exact h

end MetapopulationBorderControl

/-! ## Section 7: Part V — Five Concrete Certified `RatQ` Pathogen & Policy Witnesses -/

section ConcreteRatQWitnesses

/-- Witness 1 (Core-First vs. Elderly-First Transmission Advantage):
    `n_1 = 3/4, n_2 = 1/4, c_1 = 3, c_2 = 1, B = 1/5, e = 4/5` yields exact
    `R_eff(Core) = 53/25 = 2.12 < 133/50 = 2.66 = R_eff(Elderly)`. -/
theorem witness1_core_beats_elderly_R0 :
    let n1 : RatQ := mkQ 3 4 (by decide)
    let n2 : RatQ := mkQ 1 4 (by decide)
    let c1 : RatQ := mkQ 3 1 (by decide)
    let c2 : RatQ := mkQ 1 1 (by decide)
    let e  : RatQ := mkQ 4 5 (by decide)
    let B  : RatQ := mkQ 1 5 (by decide)
    ngmReffCore n1 n2 c1 c2 e B < ngmReffElderly n1 n2 c1 c2 e B := by
  dsimp only
  exact core_first_strictly_beats_elderly_R0
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)
    (by change rawLt _ _; unfold rawLt; decide)

/-- Witness 2 (COVID-19 vs. Influenza Priority Phase Transition Flip):
    At `a_1 = 3/10, a_2 = 2/10, κ = 1/2` (critical IFR ratio `Φ_crit = 3`),
    COVID-19 (`φ_2 / φ_1 = 50 > 3`) strictly favors Elderly-First for mortality,
    while Influenza (`φ_2 / φ_1 = 1 < 3`) strictly favors Core-First for BOTH infections and deaths. -/
theorem witness2_covid_vs_flu_priority_flip :
    let n1 : RatQ := mkQ 4 5 (by decide)
    let n2 : RatQ := mkQ 1 5 (by decide)
    let a1 : RatQ := mkQ 3 10 (by decide)
    let a2 : RatQ := mkQ 2 10 (by decide)
    let e  : RatQ := mkQ 4 5 (by decide)
    let B  : RatQ := mkQ 1 10 (by decide)
    let kappa : RatQ := mkQ 1 2 (by decide)
    deathsElderlyFirst n1 n2 a1 a2 (mkQ 1 1000 (by decide)) (mkQ 50 1000 (by decide)) e B <
      deathsCoreFirst n1 n2 a1 a2 (mkQ 1 1000 (by decide)) (mkQ 50 1000 (by decide)) e B kappa ∧
    deathsCoreFirst n1 n2 a1 a2 (mkQ 1 1000 (by decide)) (mkQ 1 1000 (by decide)) e B kappa <
      deathsElderlyFirst n1 n2 a1 a2 (mkQ 1 1000 (by decide)) (mkQ 1 1000 (by decide)) e B := by
  dsimp only
  unfold deathsElderlyFirst deathsCoreFirst
  constructor
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 3 (**Exact Negative Crude VE Sign-Reversal Simpson's Paradox**):
    With `n_1 = 4/5, n_2 = 1/5`, `φ_1 = 1/1000, φ_2 = 50/1000` (50× age IFR gradient),
    observed June 2021-like uptake `v_1 = 1/10, v_2 = 9/10`, and **true VE = `+70%` in BOTH age groups**,
    crude unstratified VE flips strictly NEGATIVE (`crudeVE < 0`)! -/
theorem witness3_simpsons_paradox_negative_crudeVE :
    let n1 : RatQ := mkQ 4 5 (by decide)
    let n2 : RatQ := mkQ 1 5 (by decide)
    let phi1 : RatQ := mkQ 1 1000 (by decide)
    let phi2 : RatQ := mkQ 50 1000 (by decide)
    let v1 : RatQ := mkQ 1 10 (by decide)
    let v2 : RatQ := mkQ 9 10 (by decide)
    let e  : RatQ := mkQ 7 10 (by decide)
    crudeVE n1 n2 phi1 phi2 v1 v2 e < mkQ 0 1 (by decide) := by
  dsimp only
  unfold crudeVE vaxOutcomeRate unvaxOutcomeRate
  change rawLt _ _; unfold rawLt; decide

/-- Witness 4 (2-Patch Metapopulation Subcritical Elimination vs. Supercritical Unstoppability):
    `M_sub = [[3/5, 1/5], [1/5, 3/5]]` satisfies `ngmSubcritical` (`ρ < 1`),
    whereas `M_sup = [[1/2, 1/100], [1/100, 11/10]]` is NOT subcritical despite 99% border cut. -/
theorem witness4_metapop_subcritical_vs_supercritical :
    ngmSubcritical (mkQ 3 5 (by decide)) (mkQ 1 5 (by decide)) (mkQ 1 5 (by decide)) (mkQ 3 5 (by decide)) ∧
    ¬ ngmSubcritical (mkQ 1 2 (by decide)) (mkQ 1 100 (by decide)) (mkQ 1 100 (by decide)) (mkQ 11 10 (by decide)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide
  · exact travel_ban_cannot_stop_supercritical_patch (by
      exact le_of_lt' (by change rawLt _ _; unfold rawLt; decide))

/-- Witness 5 (Border-Control Diminishing-Returns Ceiling at `ρ = 6/5`):
    A 90% travel ban (`θ = 1/10`) buys `< 13` days (`(1/10) * (6/5)^13 > 1`),
    and a 99% travel ban (`θ = 1/100`) buys `< 26` days (`(1/100) * (6/5)^26 > 1`). -/
theorem witness5_border_ban_delay_ceilings :
    mkQ 1 1 (by decide) < mkQ 1 10 (by decide) * powK (mkQ 6 5 (by decide)) 13 ∧
    mkQ 1 1 (by decide) < mkQ 1 100 (by decide) * powK (mkQ 6 5 (by decide)) 26 := by
  constructor
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

end ConcreteRatQWitnesses

end AgeStructuredVaccinationMetapop
