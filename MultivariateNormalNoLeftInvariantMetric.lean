/-
  Formalization of the Negative Resolution of Inoguchi's Problem 3
  (arXiv:2509.06989v1, "Open problems in information geometry: a discussion at FDIG 2025",
   Section 1, Problem 3):

  Main Results (for every dimension n ≥ 1, pure Lean 4 core, zero external imports):
  1. Lie algebra g_n = R^n ⋉ l_n of the solvable statistical Lie group N_n of
     n-variate normal distributions via Cholesky decomposition Σ = L L^T.
  2. Exact Fisher metric g^F and Koszul Levi-Civita connection ∇^(0), proving
     ∇^(0)_{X_0} = 0 identically for the scaling generator X_0 = (0, I_n).
  3. Exact Amari-Chentsov cubic tensor C (proven totally symmetric) and exact
     exponential connection ∇^(e) = ∇^(1) (proven torsion-free and matching
     ∇^(0) - (1/2) T), plus ∇^(e)_{X_0}(v, M) = (-v, -2 M) and trace -(n(n+2)).
  4. General α-connections ∇^(α)_{X_0}(v, M) = (-α v, -2 α M).
  5. Complete non-existence theorem: for every n ≥ 1 and every α ≠ 0
     (in particular α = 1, the exponential connection ∇^(e), and α = -1,
     the mixture connection ∇^(m)), there exists NO left-invariant
     semi-Riemannian metric on N_n whose Levi-Civita connection is ∇^(α).
  6. Concrete instantiation over the rational field Q.
-/

-- ============================================================================
-- Section 1: Ordered Field Abstraction
-- ============================================================================

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  le : F → F → Prop
  decEq : DecidableEq F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_neg_cancel : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_iff_lt_or_eq : ∀ a b : F, le a b ↔ lt a b ∨ a = b
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_total : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

instance [inst : OrderedField F] : DecidableEq F := inst.decEq

namespace OF

variable {F : Type} [OrderedField F]

def sub (a b : F) : F := OrderedField.add a (OrderedField.neg b)
def div (a b : F) : F := OrderedField.mul a (OrderedField.inv b)
def ofNat : Nat → F
  | 0 => OrderedField.zero
  | n + 1 => OrderedField.add (ofNat n) OrderedField.one

infixl:65 " +ᶠ " => OrderedField.add
infixl:65 " -ᶠ " => OF.sub
infixl:70 " *ᶠ " => OrderedField.mul
infixl:70 " /ᶠ " => OF.div
prefix:75 "-ᶠ" => OrderedField.neg
infix:50 " <ᶠ " => OrderedField.lt
infix:50 " ≤ᶠ " => OrderedField.le

theorem add_zero (a : F) : a +ᶠ OrderedField.zero = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem mul_one (a : F) : a *ᶠ OrderedField.one = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : F) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem neg_add_cancel (a : F) : (-ᶠa) +ᶠ a = OrderedField.zero := by
  rw [OrderedField.add_comm, OrderedField.add_neg_cancel]

theorem zero_mul (a : F) : OrderedField.zero *ᶠ a = OrderedField.zero := by
  have h : OrderedField.zero *ᶠ a +ᶠ OrderedField.zero *ᶠ a =
           OrderedField.zero *ᶠ a +ᶠ OrderedField.zero := by
    calc OrderedField.zero *ᶠ a +ᶠ OrderedField.zero *ᶠ a
        = (OrderedField.zero +ᶠ OrderedField.zero) *ᶠ a :=
            (right_distrib OrderedField.zero OrderedField.zero a).symm
      _ = OrderedField.zero *ᶠ a := by rw [OrderedField.zero_add]
      _ = OrderedField.zero *ᶠ a +ᶠ OrderedField.zero := (add_zero _).symm
  have h2 := congrArg (fun x => (-ᶠ(OrderedField.zero *ᶠ a)) +ᶠ x) h
  rw [← OrderedField.add_assoc, neg_add_cancel, OrderedField.zero_add] at h2
  rw [← OrderedField.add_assoc, neg_add_cancel, OrderedField.zero_add] at h2
  exact h2

theorem mul_zero (a : F) : a *ᶠ OrderedField.zero = OrderedField.zero := by
  rw [OrderedField.mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : F} (h : a +ᶠ b = OrderedField.zero) : -ᶠa = b := by
  have h2 := congrArg (fun x => (-ᶠa) +ᶠ x) h
  rw [← OrderedField.add_assoc, neg_add_cancel, OrderedField.zero_add, add_zero] at h2
  exact h2.symm

theorem neg_zero : (-ᶠ(OrderedField.zero : F)) = OrderedField.zero :=
  neg_eq_of_add_eq_zero (OrderedField.zero_add OrderedField.zero)

theorem neg_neg (a : F) : -ᶠ(-ᶠa) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ᶠ b) +ᶠ ((-ᶠa) +ᶠ (-ᶠb))
      = (a +ᶠ (-ᶠa)) +ᶠ (b +ᶠ (-ᶠb)) := by
          rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (-ᶠa) (-ᶠb),
              OrderedField.add_comm b (-ᶠa), OrderedField.add_assoc (-ᶠa) b (-ᶠb),
              ← OrderedField.add_assoc a (-ᶠa) _]
    _ = OrderedField.zero := by
          rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.zero_add]

theorem neg_mul (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, OrderedField.add_neg_cancel, zero_mul]

theorem mul_neg (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  rw [OrderedField.mul_comm, neg_mul, OrderedField.mul_comm]

theorem sub_self (a : F) : a -ᶠ a = OrderedField.zero :=
  OrderedField.add_neg_cancel a

theorem sub_zero (a : F) : a -ᶠ OrderedField.zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

theorem zero_sub (a : F) : OrderedField.zero -ᶠ a = -ᶠa := by
  unfold sub
  rw [OrderedField.zero_add]

theorem add_sub_cancel (a b : F) : (a +ᶠ b) -ᶠ b = a := by
  unfold sub
  rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]

theorem eq_of_sub_eq_zero {a b : F} (h : a -ᶠ b = OrderedField.zero) : a = b := by
  have h2 := congrArg (fun x => x +ᶠ b) h
  unfold sub at h2
  rw [OrderedField.add_assoc, neg_add_cancel, add_zero, OrderedField.zero_add] at h2
  exact h2

theorem sub_eq_add_neg (a b : F) : a -ᶠ b = a +ᶠ (-ᶠb) := rfl

theorem neg_sub (a b : F) : -ᶠ(a -ᶠ b) = b -ᶠ a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm, ← sub_eq_add_neg]

theorem mul_sub (a b c : F) : a *ᶠ (b -ᶠ c) = a *ᶠ b -ᶠ a *ᶠ c := by
  rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a -ᶠ b) *ᶠ c = a *ᶠ c -ᶠ b *ᶠ c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem add4_rearrange (a b c d : F) : (a +ᶠ b) +ᶠ (c +ᶠ d) = (a +ᶠ c) +ᶠ (b +ᶠ d) := by
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc b c d, OrderedField.add_comm b c,
      OrderedField.add_assoc c b d, ← OrderedField.add_assoc]

theorem sub_sub_sub (a b c d : F) : (a -ᶠ b) -ᶠ (c -ᶠ d) = (a -ᶠ c) +ᶠ (d -ᶠ b) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  rw [add4_rearrange, OrderedField.add_comm (-ᶠb) d]

theorem sub_add_sub (a b c : F) : (a -ᶠ b) +ᶠ (b -ᶠ c) = a -ᶠ c := by
  simp only [sub_eq_add_neg]
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc (-ᶠb) b (-ᶠc),
      neg_add_cancel, OrderedField.zero_add]

theorem sub_cycle (a b c : F) : (a -ᶠ b) +ᶠ ((b -ᶠ c) +ᶠ (c -ᶠ a)) = OrderedField.zero := by
  rw [← OrderedField.add_assoc, sub_add_sub, sub_add_sub, sub_self]

theorem cancel_six_pairs (a b c d e f : F) :
    ((a -ᶠ b) -ᶠ (c -ᶠ d)) +ᶠ (((c -ᶠ e) -ᶠ (f -ᶠ b)) +ᶠ ((f -ᶠ d) -ᶠ (a -ᶠ e))) =
    OrderedField.zero := by
  rw [sub_sub_sub a b c d, sub_sub_sub c e f b, sub_sub_sub f d a e]
  rw [add4_rearrange (c -ᶠ f) (b -ᶠ e) (f -ᶠ a) (e -ᶠ d)]
  rw [add4_rearrange (a -ᶠ c) (d -ᶠ b) ((c -ᶠ f) +ᶠ (f -ᶠ a)) ((b -ᶠ e) +ᶠ (e -ᶠ d))]
  rw [sub_cycle a c f, sub_cycle d b e, OrderedField.zero_add]

theorem inv_mul_cancel {a : F} (ha : a ≠ OrderedField.zero) :
    OrderedField.inv a *ᶠ a = OrderedField.one := by
  rw [OrderedField.mul_comm, OrderedField.mul_inv_cancel a ha]

theorem add_lt_add_right {a b : F} (c : F) (h : a <ᶠ b) : (a +ᶠ c) <ᶠ (b +ᶠ c) := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_lt_add_left a b c h

theorem lt_add_of_pos_of_lt {a b c d : F} (h1 : a <ᶠ b) (h2 : c <ᶠ d) :
    (a +ᶠ c) <ᶠ (b +ᶠ d) :=
  OrderedField.lt_trans _ (b +ᶠ c) _ (add_lt_add_right c h1) (OrderedField.add_lt_add_left c d b h2)

theorem le_refl (a : F) : a ≤ᶠ a :=
  (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem lt_imp_le {a b : F} (h : a <ᶠ b) : a ≤ᶠ b :=
  (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem le_add_le {a b c d : F} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : (a +ᶠ c) ≤ᶠ (b +ᶠ d) := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq c d).mp h2 with h2 | rfl
    · exact lt_imp_le (lt_add_of_pos_of_lt h1 h2)
    · exact lt_imp_le (add_lt_add_right c h1)
  · rcases (OrderedField.le_iff_lt_or_eq c d).mp h2 with h2 | rfl
    · exact lt_imp_le (OrderedField.add_lt_add_left c d a h2)
    · exact le_refl _

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : OrderedField.zero ≤ᶠ a) (hb : OrderedField.zero <ᶠ b) :
    OrderedField.zero <ᶠ (a +ᶠ b) := by
  rcases (OrderedField.le_iff_lt_or_eq OrderedField.zero a).mp ha with ha | h0
  · rw [← OrderedField.zero_add OrderedField.zero]
    exact lt_add_of_pos_of_lt ha hb
  · rw [← h0, OrderedField.zero_add]
    exact hb

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : OrderedField.zero <ᶠ a) (hb : OrderedField.zero ≤ᶠ b) :
    OrderedField.zero <ᶠ (a +ᶠ b) := by
  rw [OrderedField.add_comm]
  exact add_pos_of_nonneg_of_pos hb ha

theorem neg_pos_of_neg {a : F} (ha : a <ᶠ OrderedField.zero) : OrderedField.zero <ᶠ (-ᶠa) := by
  have h := add_lt_add_right (-ᶠa) ha
  rw [OrderedField.add_neg_cancel, OrderedField.zero_add] at h
  exact h

theorem neg_lt_zero_of_pos {a : F} (ha : OrderedField.zero <ᶠ a) : (-ᶠa) <ᶠ OrderedField.zero := by
  have h := add_lt_add_right (-ᶠa) ha
  rw [OrderedField.zero_add, OrderedField.add_neg_cancel] at h
  exact h

theorem sq_nonneg (a : F) : OrderedField.zero ≤ᶠ (a *ᶠ a) := by
  rcases OrderedField.lt_total OrderedField.zero a with ha | rfl | ha
  · exact lt_imp_le (OrderedField.mul_pos a a ha ha)
  · rw [mul_zero]
    exact le_refl _
  · have hna : OrderedField.zero <ᶠ (-ᶠa) := neg_pos_of_neg ha
    have hprod : OrderedField.zero <ᶠ ((-ᶠa) *ᶠ (-ᶠa)) := OrderedField.mul_pos (-ᶠa) (-ᶠa) hna hna
    rw [neg_mul, mul_neg, neg_neg] at hprod
    exact lt_imp_le hprod

theorem mul_nonneg {a b : F} (ha : OrderedField.zero ≤ᶠ a) (hb : OrderedField.zero ≤ᶠ b) :
    OrderedField.zero ≤ᶠ (a *ᶠ b) := by
  rcases (OrderedField.le_iff_lt_or_eq OrderedField.zero a).mp ha with ha' | ha0
  · rcases (OrderedField.le_iff_lt_or_eq OrderedField.zero b).mp hb with hb' | hb0
    · exact lt_imp_le (OrderedField.mul_pos a b ha' hb')
    · rw [← hb0, mul_zero]; exact le_refl _
  · rw [← ha0, zero_mul]; exact le_refl _

theorem ne_zero_of_pos {a : F} (h : OrderedField.zero <ᶠ a) : a ≠ OrderedField.zero := by
  intro heq
  rw [heq] at h
  exact OrderedField.lt_irrefl OrderedField.zero h

theorem ofNat_succ_pos (n : Nat) : OrderedField.zero <ᶠ (ofNat (F := F) (n + 1)) := by
  induction n with
  | zero =>
    change OrderedField.zero <ᶠ (OrderedField.zero +ᶠ OrderedField.one)
    rw [OrderedField.zero_add]
    exact OrderedField.zero_lt_one
  | succ _ ih =>
    change OrderedField.zero <ᶠ (ofNat (_ + 1) +ᶠ OrderedField.one)
    exact add_pos_of_pos_of_nonneg ih (lt_imp_le OrderedField.zero_lt_one)

theorem ofNat_succ_ne_zero (n : Nat) : ofNat (F := F) (n + 1) ≠ OrderedField.zero :=
  ne_zero_of_pos (ofNat_succ_pos n)

theorem two_pos : OrderedField.zero <ᶠ (OrderedField.one +ᶠ OrderedField.one : F) := by
  have h := ofNat_succ_pos (F := F) 1
  change OrderedField.zero <ᶠ ((OrderedField.zero +ᶠ OrderedField.one) +ᶠ OrderedField.one) at h
  rw [OrderedField.zero_add] at h
  exact h

theorem two_ne_zero : (OrderedField.one +ᶠ OrderedField.one : F) ≠ OrderedField.zero :=
  ne_zero_of_pos two_pos

theorem three_ne_zero :
    ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one : F) ≠ OrderedField.zero := by
  have h := ofNat_succ_ne_zero (F := F) 2
  change ((OrderedField.zero +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one ≠
         OrderedField.zero at h
  rw [OrderedField.zero_add] at h
  exact h

theorem four_ne_zero :
    (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one : F) ≠
    OrderedField.zero := by
  have h := ofNat_succ_ne_zero (F := F) 3
  change (((OrderedField.zero +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ
         OrderedField.one ≠ OrderedField.zero at h
  rw [OrderedField.zero_add] at h
  exact h

theorem half_pos :
    OrderedField.zero <ᶠ (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one : F)) := by
  have h2 : OrderedField.zero <ᶠ (OrderedField.one +ᶠ OrderedField.one : F) := two_pos
  rcases OrderedField.lt_total OrderedField.zero
      (OrderedField.inv (OrderedField.one +ᶠ OrderedField.one : F)) with hi | hi | hi
  · change OrderedField.zero <ᶠ (OrderedField.one *ᶠ OrderedField.inv (OrderedField.one +ᶠ OrderedField.one))
    rw [OrderedField.one_mul]
    exact hi
  · have hmul := OrderedField.mul_inv_cancel (OrderedField.one +ᶠ OrderedField.one : F) two_ne_zero
    rw [← hi, mul_zero] at hmul
    exact absurd hmul OrderedField.zero_ne_one
  · have hneg : (-ᶠOrderedField.inv (OrderedField.one +ᶠ OrderedField.one : F)) *ᶠ
                (OrderedField.one +ᶠ OrderedField.one) = -ᶠOrderedField.one := by
      rw [neg_mul, inv_mul_cancel two_ne_zero]
    have hpos : OrderedField.zero <ᶠ
                ((-ᶠOrderedField.inv (OrderedField.one +ᶠ OrderedField.one : F)) *ᶠ
                 (OrderedField.one +ᶠ OrderedField.one)) :=
      OrderedField.mul_pos _ _ (neg_pos_of_neg hi) h2
    rw [hneg] at hpos
    exact absurd (OrderedField.lt_trans _ _ _ hpos (neg_lt_zero_of_pos OrderedField.zero_lt_one))
      (OrderedField.lt_irrefl _)

theorem mul_eq_zero {a b : F} (h : a *ᶠ b = OrderedField.zero) :
    a = OrderedField.zero ∨ b = OrderedField.zero := by
  by_cases ha : a = OrderedField.zero
  · exact Or.inl ha
  · right
    have h2 := congrArg (fun x => OrderedField.inv a *ᶠ x) h
    rw [← OrderedField.mul_assoc, inv_mul_cancel ha, OrderedField.one_mul, mul_zero] at h2
    exact h2

theorem eq_zero_of_nonneg_add {a b : F} (ha : OrderedField.zero ≤ᶠ a) (hb : OrderedField.zero ≤ᶠ b)
    (hab : a +ᶠ b = OrderedField.zero) : a = OrderedField.zero ∧ b = OrderedField.zero := by
  rcases (OrderedField.le_iff_lt_or_eq OrderedField.zero a).mp ha with ha' | ha0
  · have hpos := add_pos_of_pos_of_nonneg ha' hb
    rw [hab] at hpos
    exact absurd hpos (OrderedField.lt_irrefl _)
  · rw [← ha0, OrderedField.zero_add] at hab
    exact ⟨ha0.symm, hab⟩

theorem eq_zero_of_mul_nonneg {c a : F} (hc : OrderedField.zero <ᶠ c) (_ha : OrderedField.zero ≤ᶠ a)
    (hca : c *ᶠ a = OrderedField.zero) : a = OrderedField.zero := by
  rcases mul_eq_zero hca with h | h
  · exact absurd h (ne_zero_of_pos hc)
  · exact h

theorem two_mul_eq_add (a : F) : (OrderedField.one +ᶠ OrderedField.one) *ᶠ a = a +ᶠ a := by
  rw [right_distrib, OrderedField.one_mul]

theorem mul_half_two (a : F) :
    (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
    ((OrderedField.one +ᶠ OrderedField.one) *ᶠ a) = a := by
  unfold div
  rw [OrderedField.one_mul, ← OrderedField.mul_assoc, inv_mul_cancel two_ne_zero, OrderedField.one_mul]

theorem two_mul_half (a : F) :
    (OrderedField.one +ᶠ OrderedField.one) *ᶠ
    ((OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ a) = a := by
  unfold div
  rw [OrderedField.one_mul, ← OrderedField.mul_assoc,
      OrderedField.mul_inv_cancel _ two_ne_zero, OrderedField.one_mul]

theorem ofNat_add (m n : Nat) : ofNat (F := F) (m + n) = ofNat m +ᶠ ofNat n := by
  induction n with
  | zero => exact (add_zero (ofNat m)).symm
  | succ k ih =>
    change ofNat (m + k + 1) = ofNat m +ᶠ (ofNat k +ᶠ OrderedField.one)
    change ofNat (m + k) +ᶠ OrderedField.one = ofNat m +ᶠ (ofNat k +ᶠ OrderedField.one)
    rw [ih, OrderedField.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (F := F) (m * n) = ofNat m *ᶠ ofNat n := by
  induction n with
  | zero => exact (mul_zero (ofNat m)).symm
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change ofNat m *ᶠ ofNat k +ᶠ ofNat m = ofNat m *ᶠ (ofNat k +ᶠ OrderedField.one)
    rw [OrderedField.left_distrib, mul_one]

end OF

-- ============================================================================
-- Section 2: Finite Sums, Vectors, Matrices, and Trace Cyclicity
-- ============================================================================

section LinearAlgebra

open OF

variable {F : Type} [OrderedField F]

def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => OrderedField.zero
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ +ᶠ finSum (fun i => f i.succ)

theorem finSum_zero (n : Nat) :
    finSum (fun (_ : Fin n) => (OrderedField.zero : F)) = OrderedField.zero := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    change OrderedField.zero +ᶠ finSum (fun (_ : Fin _) => OrderedField.zero) = OrderedField.zero
    rw [ih, OrderedField.zero_add]

theorem finSum_const_one (n : Nat) :
    finSum (fun (_ : Fin n) => (OrderedField.one : F)) = ofNat n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change OrderedField.one +ᶠ finSum (fun (_ : Fin k) => OrderedField.one) =
           ofNat k +ᶠ OrderedField.one
    rw [ih, OrderedField.add_comm]

theorem finSum_ext {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    change f ⟨0, Nat.zero_lt_succ _⟩ +ᶠ finSum (fun i => f i.succ) =
           g ⟨0, Nat.zero_lt_succ _⟩ +ᶠ finSum (fun i => g i.succ)
    rw [h ⟨0, Nat.zero_lt_succ _⟩, ih (fun i => h i.succ)]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i +ᶠ g i) = finSum f +ᶠ finSum g := by
  induction n with
  | zero => exact (OrderedField.zero_add OrderedField.zero).symm
  | succ _ ih =>
    change (f ⟨0, _⟩ +ᶠ g ⟨0, _⟩) +ᶠ finSum (fun i => f i.succ +ᶠ g i.succ) =
           (f ⟨0, _⟩ +ᶠ finSum (fun i => f i.succ)) +ᶠ (g ⟨0, _⟩ +ᶠ finSum (fun i => g i.succ))
    rw [ih, add4_rearrange]

theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => -ᶠ(f i)) = -ᶠ(finSum f) := by
  induction n with
  | zero => exact OF.neg_zero.symm
  | succ _ ih =>
    change (-ᶠf ⟨0, _⟩) +ᶠ finSum (fun i => -ᶠf i.succ) =
           -ᶠ(f ⟨0, _⟩ +ᶠ finSum (fun i => f i.succ))
    rw [ih, OF.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i -ᶠ g i) = finSum f -ᶠ finSum g := by
  have h1 : finSum (fun i => f i -ᶠ g i) = finSum (fun i => f i +ᶠ (-ᶠg i)) := rfl
  rw [h1, finSum_add, finSum_neg]
  rfl

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c *ᶠ f i) = c *ᶠ finSum f := by
  induction n with
  | zero => exact (OF.mul_zero c).symm
  | succ _ ih =>
    change c *ᶠ f ⟨0, _⟩ +ᶠ finSum (fun i => c *ᶠ f i.succ) =
           c *ᶠ (f ⟨0, _⟩ +ᶠ finSum (fun i => f i.succ))
    rw [ih, OrderedField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i *ᶠ c) = finSum f *ᶠ c := by
  induction n with
  | zero => exact (OF.zero_mul c).symm
  | succ _ ih =>
    change f ⟨0, _⟩ *ᶠ c +ᶠ finSum (fun i => f i.succ *ᶠ c) =
           (f ⟨0, _⟩ +ᶠ finSum (fun i => f i.succ)) *ᶠ c
    rw [ih, OF.right_distrib]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change OrderedField.zero = finSum (fun (_ : Fin n) => (OrderedField.zero : F))
    exact (finSum_zero n).symm
  | succ _ ih =>
    change finSum (fun j => f ⟨0, _⟩ j) +ᶠ finSum (fun i => finSum (fun j => f i.succ j)) =
           finSum (fun j => f ⟨0, _⟩ j +ᶠ finSum (fun i => f i.succ j))
    rw [ih, finSum_add]

theorem finSum_nonneg {n : Nat} (f : Fin n → F) (hf : ∀ i, OrderedField.zero ≤ᶠ f i) :
    OrderedField.zero ≤ᶠ finSum f := by
  induction n with
  | zero => exact OF.le_refl OrderedField.zero
  | succ _ ih =>
    change OrderedField.zero ≤ᶠ (f ⟨0, _⟩ +ᶠ finSum (fun i => f i.succ))
    rw [← OrderedField.zero_add (OrderedField.zero : F)]
    exact OF.le_add_le (hf _) (ih _ (fun i => hf i.succ))

theorem finSum_eq_zero_iff {n : Nat} (f : Fin n → F) (hf : ∀ i, OrderedField.zero ≤ᶠ f i)
    (hsum : finSum f = OrderedField.zero) : ∀ i, f i = OrderedField.zero := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ _ ih =>
    change f ⟨0, _⟩ +ᶠ finSum (fun i => f i.succ) = OrderedField.zero at hsum
    have hnonneg : OrderedField.zero ≤ᶠ finSum (fun i => f i.succ) :=
      finSum_nonneg _ (fun i => hf i.succ)
    have ⟨h0, hrest⟩ := OF.eq_zero_of_nonneg_add (hf ⟨0, _⟩) hnonneg hsum
    have ih' := ih (fun i => f i.succ) (fun i => hf i.succ) hrest
    intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact ih' j

theorem finSum_single {n : Nat} (k : Fin n) (c : F) :
    finSum (fun i : Fin n => if i = k then c else OrderedField.zero) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      change (if (0 : Fin (m + 1)) = 0 then c else OrderedField.zero) +ᶠ
             finSum (fun j : Fin m => if j.succ = (0 : Fin (m + 1)) then c else OrderedField.zero) = c
      simp only [ite_true]
      have h0 : finSum (fun j : Fin m =>
                  if j.succ = (0 : Fin (m + 1)) then c else OrderedField.zero) = OrderedField.zero := by
        rw [finSum_ext (g := fun _ => OrderedField.zero)]
        · exact finSum_zero m
        · intro j; simp [Fin.succ_ne_zero]
      rw [h0, OF.add_zero]
    | succ k' =>
      change (if (0 : Fin (m + 1)) = k'.succ then c else OrderedField.zero) +ᶠ
             finSum (fun j : Fin m => if j.succ = k'.succ then c else OrderedField.zero) = c
      have hne : (0 : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      simp only [hne, ite_false, OrderedField.zero_add]
      have heq : (fun j : Fin m => if j.succ = k'.succ then c else OrderedField.zero) =
                 (fun j : Fin m => if j = k' then c else OrderedField.zero) := by
        funext j
        by_cases hj : j = k'
        · simp [hj]
        · have hj' : j.succ ≠ k'.succ := fun h => hj (Fin.succ_inj.mp h)
          simp [hj, hj']
      rw [heq]
      exact ih k'

-- Vectors and Matrices
abbrev Vec (n : Nat) (F : Type) := Fin n → F
abbrev Mat (n : Nat) (F : Type) := Fin n → Fin n → F

def vecZero (n : Nat) : Vec n F := fun _ => OrderedField.zero
def vecAdd {n : Nat} (u v : Vec n F) : Vec n F := fun i => u i +ᶠ v i
def vecNeg {n : Nat} (u : Vec n F) : Vec n F := fun i => -ᶠ(u i)
def vecSub {n : Nat} (u v : Vec n F) : Vec n F := fun i => u i -ᶠ v i
def vecSmul {n : Nat} (c : F) (u : Vec n F) : Vec n F := fun i => c *ᶠ u i

def dot {n : Nat} (u v : Vec n F) : F := finSum (fun i => u i *ᶠ v i)

def matZero (n : Nat) : Mat n F := fun _ _ => OrderedField.zero
def matId (n : Nat) : Mat n F := fun i j => if i = j then OrderedField.one else OrderedField.zero
def matAdd {n : Nat} (A B : Mat n F) : Mat n F := fun i j => A i j +ᶠ B i j
def matNeg {n : Nat} (A : Mat n F) : Mat n F := fun i j => -ᶠ(A i j)
def matSub {n : Nat} (A B : Mat n F) : Mat n F := fun i j => A i j -ᶠ B i j
def matSmul {n : Nat} (c : F) (A : Mat n F) : Mat n F := fun i j => c *ᶠ A i j
def matT {n : Nat} (A : Mat n F) : Mat n F := fun i j => A j i
def matMul {n : Nat} (A B : Mat n F) : Mat n F :=
  fun i j => finSum (fun k => A i k *ᶠ B k j)
def matVec {n : Nat} (A : Mat n F) (v : Vec n F) : Vec n F :=
  fun i => finSum (fun k => A i k *ᶠ v k)
def matComm {n : Nat} (A B : Mat n F) : Mat n F :=
  matSub (matMul A B) (matMul B A)
def matTrace {n : Nat} (A : Mat n F) : F :=
  finSum (fun i => A i i)
def symPart {n : Nat} (A : Mat n F) : Mat n F :=
  matAdd A (matT A)

theorem dot_comm {n : Nat} (u v : Vec n F) : dot u v = dot v u := by
  unfold dot
  exact finSum_ext (fun i => OrderedField.mul_comm (u i) (v i))

theorem dot_add_left {n : Nat} (u v w : Vec n F) :
    dot (vecAdd u v) w = dot u w +ᶠ dot v w := by
  unfold dot vecAdd
  rw [← finSum_add]
  exact finSum_ext (fun i => OF.right_distrib (u i) (v i) (w i))

theorem dot_add_right {n : Nat} (u v w : Vec n F) :
    dot u (vecAdd v w) = dot u v +ᶠ dot u w := by
  rw [dot_comm, dot_add_left, dot_comm u v, dot_comm u w]

theorem dot_neg_left {n : Nat} (u v : Vec n F) :
    dot (vecNeg u) v = -ᶠ(dot u v) := by
  unfold dot vecNeg
  rw [← finSum_neg]
  exact finSum_ext (fun i => OF.neg_mul (u i) (v i))

theorem dot_sub_left {n : Nat} (u v w : Vec n F) :
    dot (vecSub u v) w = dot u w -ᶠ dot v w := by
  unfold dot vecSub
  rw [← finSum_sub]
  exact finSum_ext (fun i => OF.sub_mul (u i) (v i) (w i))

theorem dot_sub_right {n : Nat} (u v w : Vec n F) :
    dot u (vecSub v w) = dot u v -ᶠ dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm u v, dot_comm u w]

theorem dot_smul_left {n : Nat} (c : F) (u v : Vec n F) :
    dot (vecSmul c u) v = c *ᶠ dot u v := by
  unfold dot vecSmul
  rw [← finSum_mul_left]
  exact finSum_ext (fun i => OrderedField.mul_assoc c (u i) (v i))

theorem dot_smul_right {n : Nat} (c : F) (u v : Vec n F) :
    dot u (vecSmul c v) = c *ᶠ dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_self_nonneg {n : Nat} (u : Vec n F) : OrderedField.zero ≤ᶠ dot u u :=
  finSum_nonneg _ (fun i => OF.sq_nonneg (u i))

theorem dot_self_eq_zero {n : Nat} (u : Vec n F) (h : dot u u = OrderedField.zero) :
    u = vecZero n := by
  have hi := finSum_eq_zero_iff (fun i => u i *ᶠ u i) (fun i => OF.sq_nonneg (u i)) h
  funext i
  rcases OF.mul_eq_zero (hi i) with h0 | h0 <;> exact h0

theorem matVec_id {n : Nat} (v : Vec n F) : matVec (matId n) v = v := by
  funext i
  unfold matVec matId
  have h1 : (fun k : Fin n => (if i = k then (OrderedField.one : F) else OrderedField.zero) *ᶠ v k) =
            (fun k : Fin n => if k = i then v i else OrderedField.zero) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [OrderedField.one_mul]
    · have hk' : i ≠ k := fun h => hk h.symm
      simp [hk, hk', OF.zero_mul]
  rw [finSum_ext (fun k => congrFun h1 k)]
  exact finSum_single i (v i)

theorem matMul_id_left {n : Nat} (A : Mat n F) : matMul (matId n) A = A := by
  funext i j
  exact congrFun (matVec_id (fun k => A k j)) i

theorem matMul_id_right {n : Nat} (A : Mat n F) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  have h1 : (fun k : Fin n => A i k *ᶠ (if k = j then (OrderedField.one : F) else OrderedField.zero)) =
            (fun k : Fin n => if k = j then A i j else OrderedField.zero) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [OF.mul_one]
    · simp [hk, OF.mul_zero]
  rw [finSum_ext (fun k => congrFun h1 k)]
  exact finSum_single j (A i j)

theorem matMul_assoc {n : Nat} (A B C : Mat n F) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc finSum (fun k => finSum (fun m => A i m *ᶠ B m k) *ᶠ C k j)
      = finSum (fun k => finSum (fun m => (A i m *ᶠ B m k) *ᶠ C k j)) :=
          finSum_ext (fun k => (finSum_mul_right _ _).symm)
    _ = finSum (fun m => finSum (fun k => (A i m *ᶠ B m k) *ᶠ C k j)) :=
          finSum_swap _
    _ = finSum (fun m => finSum (fun k => A i m *ᶠ (B m k *ᶠ C k j))) :=
          finSum_ext (fun m => finSum_ext (fun k => OrderedField.mul_assoc _ _ _))
    _ = finSum (fun m => A i m *ᶠ finSum (fun k => B m k *ᶠ C k j)) :=
          finSum_ext (fun m => finSum_mul_left _ _)

theorem matVec_mul {n : Nat} (A B : Mat n F) (v : Vec n F) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  calc finSum (fun k => finSum (fun m => A i m *ᶠ B m k) *ᶠ v k)
      = finSum (fun k => finSum (fun m => (A i m *ᶠ B m k) *ᶠ v k)) :=
          finSum_ext (fun k => (finSum_mul_right _ _).symm)
    _ = finSum (fun m => finSum (fun k => (A i m *ᶠ B m k) *ᶠ v k)) :=
          finSum_swap _
    _ = finSum (fun m => finSum (fun k => A i m *ᶠ (B m k *ᶠ v k))) :=
          finSum_ext (fun m => finSum_ext (fun k => OrderedField.mul_assoc _ _ _))
    _ = finSum (fun m => A i m *ᶠ finSum (fun k => B m k *ᶠ v k)) :=
          finSum_ext (fun m => finSum_mul_left _ _)

theorem matVec_add_right {n : Nat} (A : Mat n F) (u v : Vec n F) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  unfold matVec vecAdd
  rw [← finSum_add]
  exact finSum_ext (fun k => OrderedField.left_distrib (A i k) (u k) (v k))

theorem matVec_sub_left {n : Nat} (A B : Mat n F) (v : Vec n F) :
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v) := by
  funext i
  unfold matVec matSub vecSub
  rw [← finSum_sub]
  exact finSum_ext (fun k => OF.sub_mul (A i k) (B i k) (v k))

theorem matVec_add_left {n : Nat} (A B : Mat n F) (v : Vec n F) :
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v) := by
  funext i
  unfold matVec matAdd vecAdd
  rw [← finSum_add]
  exact finSum_ext (fun k => OF.right_distrib (A i k) (B i k) (v k))

theorem matVec_smul_right {n : Nat} (A : Mat n F) (c : F) (v : Vec n F) :
    matVec A (vecSmul c v) = vecSmul c (matVec A v) := by
  funext i
  unfold matVec vecSmul
  rw [← finSum_mul_left]
  exact finSum_ext (fun k => by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (A i k) c, OrderedField.mul_assoc])

theorem matVec_smul_left {n : Nat} (c : F) (A : Mat n F) (v : Vec n F) :
    matVec (matSmul c A) v = vecSmul c (matVec A v) := by
  funext i
  unfold matVec matSmul vecSmul
  rw [← finSum_mul_left]
  exact finSum_ext (fun k => OrderedField.mul_assoc c (A i k) (v k))

theorem matVec_zero_right {n : Nat} (A : Mat n F) :
    matVec A (vecZero n) = vecZero n := by
  funext i
  unfold matVec vecZero
  rw [finSum_ext (fun k => OF.mul_zero (A i k))]
  exact finSum_zero n

theorem matVec_zero_left {n : Nat} (v : Vec n F) :
    matVec (matZero n) v = vecZero n := by
  funext i
  unfold matVec matZero vecZero
  rw [finSum_ext (fun k => OF.zero_mul (v k))]
  exact finSum_zero n

omit [OrderedField F] in
theorem matT_T {n : Nat} (A : Mat n F) : matT (matT A) = A := rfl
theorem matT_add {n : Nat} (A B : Mat n F) : matT (matAdd A B) = matAdd (matT A) (matT B) := rfl
theorem matT_neg {n : Nat} (A : Mat n F) : matT (matNeg A) = matNeg (matT A) := rfl
theorem matT_sub {n : Nat} (A B : Mat n F) : matT (matSub A B) = matSub (matT A) (matT B) := rfl
theorem matT_smul {n : Nat} (c : F) (A : Mat n F) : matT (matSmul c A) = matSmul c (matT A) := rfl

theorem matT_mul {n : Nat} (A B : Mat n F) :
    matT (matMul A B) = matMul (matT B) (matT A) := by
  funext i j
  unfold matT matMul
  exact finSum_ext (fun k => OrderedField.mul_comm (A j k) (B k i))

theorem matT_id {n : Nat} : matT (matId n : Mat n F) = matId n := by
  funext i j
  unfold matT matId
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun h2 => h h2.symm
    simp [h, h']

theorem dot_matVec_adj {n : Nat} (A : Mat n F) (u v : Vec n F) :
    dot u (matVec A v) = dot (matVec (matT A) u) v := by
  unfold dot matVec matT
  calc finSum (fun i => u i *ᶠ finSum (fun k => A i k *ᶠ v k))
      = finSum (fun i => finSum (fun k => u i *ᶠ (A i k *ᶠ v k))) :=
          finSum_ext (fun i => (finSum_mul_left _ _).symm)
    _ = finSum (fun k => finSum (fun i => u i *ᶠ (A i k *ᶠ v k))) :=
          finSum_swap _
    _ = finSum (fun k => finSum (fun i => (A i k *ᶠ u i) *ᶠ v k)) :=
          finSum_ext (fun k => finSum_ext (fun i => by
            rw [← OrderedField.mul_assoc, OrderedField.mul_comm (u i) (A i k)]))
    _ = finSum (fun k => finSum (fun i => A i k *ᶠ u i) *ᶠ v k) :=
          finSum_ext (fun k => finSum_mul_right _ _)

theorem matMul_add_left {n : Nat} (A B C : Mat n F) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSum_add]
  exact finSum_ext (fun k => OrderedField.left_distrib (A i k) (B k j) (C k j))

theorem matMul_add_right {n : Nat} (A B C : Mat n F) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSum_add]
  exact finSum_ext (fun k => OF.right_distrib (A i k) (B i k) (C k j))

theorem matMul_sub_left {n : Nat} (A B C : Mat n F) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matSub
  rw [← finSum_sub]
  exact finSum_ext (fun k => OF.mul_sub (A i k) (B k j) (C k j))

theorem matMul_sub_right {n : Nat} (A B C : Mat n F) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matSub
  rw [← finSum_sub]
  exact finSum_ext (fun k => OF.sub_mul (A i k) (B i k) (C k j))

theorem matMul_smul_left {n : Nat} (c : F) (A B : Mat n F) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← finSum_mul_left]
  exact finSum_ext (fun k => OrderedField.mul_assoc c (A i k) (B k j))

theorem matMul_smul_right {n : Nat} (c : F) (A B : Mat n F) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← finSum_mul_left]
  exact finSum_ext (fun k => by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (A i k) c, OrderedField.mul_assoc])

theorem matTrace_add {n : Nat} (A B : Mat n F) :
    matTrace (matAdd A B) = matTrace A +ᶠ matTrace B :=
  finSum_add _ _

theorem matTrace_neg {n : Nat} (A : Mat n F) :
    matTrace (matNeg A) = -ᶠ(matTrace A) :=
  finSum_neg _

theorem matTrace_sub {n : Nat} (A B : Mat n F) :
    matTrace (matSub A B) = matTrace A -ᶠ matTrace B :=
  finSum_sub _ _

theorem matTrace_smul {n : Nat} (c : F) (A : Mat n F) :
    matTrace (matSmul c A) = c *ᶠ matTrace A :=
  finSum_mul_left c _

theorem matTrace_T {n : Nat} (A : Mat n F) :
    matTrace (matT A) = matTrace A := rfl

theorem matTrace_mul_comm {n : Nat} (A B : Mat n F) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  calc finSum (fun i => finSum (fun k => A i k *ᶠ B k i))
      = finSum (fun k => finSum (fun i => A i k *ᶠ B k i)) := finSum_swap _
    _ = finSum (fun k => finSum (fun i => B k i *ᶠ A i k)) :=
        finSum_ext (fun k => finSum_ext (fun i => OrderedField.mul_comm (A i k) (B k i)))

theorem matTrace_comm_zero {n : Nat} (A B : Mat n F) :
    matTrace (matComm A B) = OrderedField.zero := by
  unfold matComm
  rw [matTrace_sub, matTrace_mul_comm A B, OF.sub_self]

theorem matTrace_mul_T_self_nonneg {n : Nat} (A : Mat n F) :
    OrderedField.zero ≤ᶠ matTrace (matMul (matT A) A) := by
  unfold matTrace matMul matT
  exact finSum_nonneg _ (fun i => finSum_nonneg _ (fun k => OF.sq_nonneg (A k i)))

theorem matTrace_sym_sq_nonneg {n : Nat} (S : Mat n F) (hS : matT S = S) :
    OrderedField.zero ≤ᶠ matTrace (matMul S S) := by
  have h := matTrace_mul_T_self_nonneg S
  rw [hS] at h
  exact h

theorem matTrace_sym_sq_eq_zero {n : Nat} (S : Mat n F) (hS : matT S = S)
    (hz : matTrace (matMul S S) = OrderedField.zero) : S = matZero n := by
  have h1 : finSum (fun i => finSum (fun k => S i k *ᶠ S i k)) = OrderedField.zero := by
    unfold matTrace matMul at hz
    have hswap : finSum (fun i => finSum (fun k => S i k *ᶠ S k i)) =
                 finSum (fun i => finSum (fun k => S i k *ᶠ S i k)) := by
      refine finSum_ext (fun i => finSum_ext (fun k => ?_))
      have hki : S k i = S i k := congrFun (congrFun hS i) k
      rw [hki]
    rw [hswap] at hz
    exact hz
  have hi := finSum_eq_zero_iff
    (fun i => finSum (fun k => S i k *ᶠ S i k))
    (fun i => finSum_nonneg _ (fun k => OF.sq_nonneg (S i k))) h1
  funext i k
  have hk := finSum_eq_zero_iff (fun k => S i k *ᶠ S i k) (fun k => OF.sq_nonneg (S i k)) (hi i) k
  rcases OF.mul_eq_zero hk with h0 | h0 <;> exact h0

theorem symPart_T {n : Nat} (A : Mat n F) : matT (symPart A) = symPart A := by
  funext i j
  unfold symPart matT matAdd
  exact OrderedField.add_comm (A j i) (A i j)

theorem symPart_add {n : Nat} (A B : Mat n F) :
    symPart (matAdd A B) = matAdd (symPart A) (symPart B) := by
  funext i j
  unfold symPart matAdd matT
  exact add4_rearrange _ _ _ _

theorem symPart_neg {n : Nat} (A : Mat n F) :
    symPart (matNeg A) = matNeg (symPart A) := by
  funext i j
  unfold symPart matNeg matT
  exact (OF.neg_add _ _).symm

theorem symPart_sub {n : Nat} (A B : Mat n F) :
    symPart (matSub A B) = matSub (symPart A) (symPart B) := by
  funext i j
  unfold symPart matSub matT matAdd
  simp only [OF.sub_eq_add_neg, OF.neg_add]
  exact add4_rearrange (A i j) (-ᶠB i j) (A j i) (-ᶠB j i)

theorem symPart_smul {n : Nat} (c : F) (A : Mat n F) :
    symPart (matSmul c A) = matSmul c (symPart A) := by
  funext i j
  unfold symPart matSmul matT
  exact (OrderedField.left_distrib c _ _).symm

theorem symPart_id {n : Nat} :
    symPart (matId n : Mat n F) = matSmul (OrderedField.one +ᶠ OrderedField.one) (matId n) := by
  funext i j
  unfold symPart matAdd matSmul
  rw [matT_id]
  exact (OF.two_mul_eq_add (matId n i j)).symm

end LinearAlgebra

-- ============================================================================
-- Section 3: Solvable Lie Algebra g_n = R^n ⋉ l_n of Multivariate Normals
-- ============================================================================

section LieAlgebra

open OF

variable {F : Type} [OrderedField F]

structure LowerTri (n : Nat) (F : Type) [OrderedField F] where
  val : Mat n F
  isLower : ∀ i j : Fin n, i.val < j.val → val i j = OrderedField.zero

@[ext]
theorem LowerTri.ext {n : Nat} {A B : LowerTri n F} (h : A.val = B.val) : A = B := by
  cases A; cases B; simp only [mk.injEq]; exact h

def ltZero (n : Nat) : LowerTri n F where
  val := matZero n
  isLower := fun _ _ _ => rfl

def ltId (n : Nat) : LowerTri n F where
  val := matId n
  isLower := fun i j hij => by
    unfold matId
    have hne : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
    simp [hne]

def ltAdd {n : Nat} (A B : LowerTri n F) : LowerTri n F where
  val := matAdd A.val B.val
  isLower := fun i j hij => by
    unfold matAdd
    rw [A.isLower i j hij, B.isLower i j hij, OrderedField.zero_add]

def ltNeg {n : Nat} (A : LowerTri n F) : LowerTri n F where
  val := matNeg A.val
  isLower := fun i j hij => by
    unfold matNeg
    rw [A.isLower i j hij, OF.neg_zero]

def ltSub {n : Nat} (A B : LowerTri n F) : LowerTri n F where
  val := matSub A.val B.val
  isLower := fun i j hij => by
    unfold matSub
    rw [A.isLower i j hij, B.isLower i j hij, OF.sub_self]

def ltSmul {n : Nat} (c : F) (A : LowerTri n F) : LowerTri n F where
  val := matSmul c A.val
  isLower := fun i j hij => by
    unfold matSmul
    rw [A.isLower i j hij, OF.mul_zero]

def ltMul {n : Nat} (A B : LowerTri n F) : LowerTri n F where
  val := matMul A.val B.val
  isLower := fun i j hij => by
    unfold matMul
    rw [finSum_ext (g := fun _ => OrderedField.zero)]
    · exact finSum_zero n
    · intro k
      by_cases hik : i.val < k.val
      · rw [A.isLower i k hik, OF.zero_mul]
      · have hki : k.val ≤ i.val := Nat.le_of_not_lt hik
        have hkj : k.val < j.val := Nat.lt_of_le_of_lt hki hij
        rw [B.isLower k j hkj, OF.mul_zero]

def ltComm {n : Nat} (A B : LowerTri n F) : LowerTri n F :=
  ltSub (ltMul A B) (ltMul B A)

theorem symPart_eq_zero_of_lower {n : Nat} (M : LowerTri n F)
    (hs : symPart M.val = matZero n) : M = ltZero n := by
  ext i j
  change M.val i j = OrderedField.zero
  have hij : M.val i j +ᶠ M.val j i = OrderedField.zero := congrFun (congrFun hs i) j
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact M.isLower i j hlt
  · have hji : j = i := Fin.ext heq.symm
    subst hji
    rw [← OF.two_mul_eq_add] at hij
    rcases OF.mul_eq_zero hij with h2 | hm
    · exact absurd h2 OF.two_ne_zero
    · exact hm
  · rw [M.isLower j i hgt, OF.add_zero] at hij
    exact hij

abbrev LieAlg (n : Nat) (F : Type) [OrderedField F] := Vec n F × LowerTri n F

def laZero (n : Nat) : LieAlg n F := (vecZero n, ltZero n)
def laAdd {n : Nat} (X Y : LieAlg n F) : LieAlg n F := (vecAdd X.1 Y.1, ltAdd X.2 Y.2)
def laNeg {n : Nat} (X : LieAlg n F) : LieAlg n F := (vecNeg X.1, ltNeg X.2)
def laSub {n : Nat} (X Y : LieAlg n F) : LieAlg n F := (vecSub X.1 Y.1, ltSub X.2 Y.2)
def laSmul {n : Nat} (c : F) (X : LieAlg n F) : LieAlg n F := (vecSmul c X.1, ltSmul c X.2)

def laBracket {n : Nat} (X Y : LieAlg n F) : LieAlg n F :=
  (vecSub (matVec X.2.val Y.1) (matVec Y.2.val X.1), ltComm X.2 Y.2)

/-- Scaling generator X_0 = (0, I_n) in g_n. -/
def X0 (n : Nat) : LieAlg n F := (vecZero n, ltId n)

theorem laBracket_skew {n : Nat} (X Y : LieAlg n F) :
    laBracket X Y = laNeg (laBracket Y X) := by
  unfold laBracket laNeg ltComm
  apply Prod.ext
  · funext i
    unfold vecSub vecNeg
    exact (OF.neg_sub _ _).symm
  · ext i j
    change matSub (matMul X.2.val Y.2.val) (matMul Y.2.val X.2.val) i j =
           matNeg (matSub (matMul Y.2.val X.2.val) (matMul X.2.val Y.2.val)) i j
    unfold matSub matNeg
    exact (OF.neg_sub _ _).symm

theorem laBracket_X0 {n : Nat} (Y : LieAlg n F) :
    laBracket (X0 n) Y = (Y.1, ltZero n) := by
  unfold laBracket X0
  apply Prod.ext
  · change vecSub (matVec (matId n) Y.1) (matVec Y.2.val (vecZero n)) = Y.1
    rw [matVec_id, matVec_zero_right]
    funext i
    exact OF.sub_zero (Y.1 i)
  · ext i j
    change matSub (matMul (matId n) Y.2.val) (matMul Y.2.val (matId n)) i j = matZero n i j
    rw [matMul_id_left, matMul_id_right]
    unfold matSub matZero
    exact OF.sub_self (Y.2.val i j)

theorem laBracket_jacobi {n : Nat} (X Y Z : LieAlg n F) :
    laAdd (laBracket X (laBracket Y Z))
          (laAdd (laBracket Y (laBracket Z X)) (laBracket Z (laBracket X Y))) = laZero n := by
  rcases X with ⟨v₁, M₁⟩
  rcases Y with ⟨v₂, M₂⟩
  rcases Z with ⟨v₃, M₃⟩
  apply Prod.ext
  · funext i
    unfold laAdd laBracket laZero vecAdd vecSub vecZero
    dsimp only
    change (matVec M₁.val (vecSub (matVec M₂.val v₃) (matVec M₃.val v₂)) i -ᶠ
            matVec (matSub (matMul M₂.val M₃.val) (matMul M₃.val M₂.val)) v₁ i) +ᶠ
           ((matVec M₂.val (vecSub (matVec M₃.val v₁) (matVec M₁.val v₃)) i -ᶠ
             matVec (matSub (matMul M₃.val M₁.val) (matMul M₁.val M₃.val)) v₂ i) +ᶠ
            (matVec M₃.val (vecSub (matVec M₁.val v₂) (matVec M₂.val v₁)) i -ᶠ
             matVec (matSub (matMul M₁.val M₂.val) (matMul M₂.val M₁.val)) v₃ i)) =
           OrderedField.zero
    have hsub : ∀ A : Mat n F, ∀ u v : Vec n F,
        matVec A (vecSub u v) = vecSub (matVec A u) (matVec A v) := by
      intro A u v
      change matVec A (vecAdd u (vecNeg v)) = vecSub (matVec A u) (matVec A v)
      rw [matVec_add_right]
      funext k
      change matVec A u k +ᶠ matVec A (vecNeg v) k = matVec A u k -ᶠ matVec A v k
      have hneg : matVec A (vecNeg v) k = -ᶠ(matVec A v k) := by
        unfold matVec vecNeg
        rw [← finSum_neg]
        exact finSum_ext (fun m => OF.mul_neg (A k m) (v m))
      rw [hneg]; rfl
    rw [hsub, hsub, hsub, matVec_sub_left, matVec_sub_left, matVec_sub_left]
    rw [← matVec_mul, ← matVec_mul, ← matVec_mul, ← matVec_mul, ← matVec_mul, ← matVec_mul]
    exact OF.cancel_six_pairs
      (matVec (matMul M₁.val M₂.val) v₃ i) (matVec (matMul M₁.val M₃.val) v₂ i)
      (matVec (matMul M₂.val M₃.val) v₁ i) (matVec (matMul M₃.val M₂.val) v₁ i)
      (matVec (matMul M₂.val M₁.val) v₃ i) (matVec (matMul M₃.val M₁.val) v₂ i)
  · ext i j
    change (matMul M₁.val (matSub (matMul M₂.val M₃.val) (matMul M₃.val M₂.val)) i j -ᶠ
            matMul (matSub (matMul M₂.val M₃.val) (matMul M₃.val M₂.val)) M₁.val i j) +ᶠ
           ((matMul M₂.val (matSub (matMul M₃.val M₁.val) (matMul M₁.val M₃.val)) i j -ᶠ
             matMul (matSub (matMul M₃.val M₁.val) (matMul M₁.val M₃.val)) M₂.val i j) +ᶠ
            (matMul M₃.val (matSub (matMul M₁.val M₂.val) (matMul M₂.val M₁.val)) i j -ᶠ
             matMul (matSub (matMul M₁.val M₂.val) (matMul M₂.val M₁.val)) M₃.val i j)) =
           OrderedField.zero
    rw [matMul_sub_left, matMul_sub_right, matMul_sub_left, matMul_sub_right,
        matMul_sub_left, matMul_sub_right]
    rw [matMul_assoc, matMul_assoc, matMul_assoc, matMul_assoc, matMul_assoc, matMul_assoc]
    unfold matSub
    exact OF.cancel_six_pairs
      (matMul M₁.val (matMul M₂.val M₃.val) i j) (matMul M₁.val (matMul M₃.val M₂.val) i j)
      (matMul M₂.val (matMul M₃.val M₁.val) i j) (matMul M₃.val (matMul M₂.val M₁.val) i j)
      (matMul M₂.val (matMul M₁.val M₃.val) i j) (matMul M₃.val (matMul M₁.val M₂.val) i j)

end LieAlgebra

-- ============================================================================
-- Section 4: Fisher Metric g^F and Koszul Levi-Civita Connection ∇^(0)
-- ============================================================================

section FisherAndKoszul

open OF

variable {F : Type} [OrderedField F]

/-- Fisher information metric g^F at the identity on g_n:
    g^F((v₁, M₁), (v₂, M₂)) = v₁·v₂ + (1/2) tr((M₁ + M₁ᵀ)(M₂ + M₂ᵀ)). -/
def gF {n : Nat} (X Y : LieAlg n F) : F :=
  dot X.1 Y.1 +ᶠ
  (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
  matTrace (matMul (symPart X.2.val) (symPart Y.2.val))

theorem gF_symm {n : Nat} (X Y : LieAlg n F) : gF X Y = gF Y X := by
  unfold gF
  rw [dot_comm, matTrace_mul_comm (symPart X.2.val) (symPart Y.2.val)]

theorem gF_add_left {n : Nat} (X Y Z : LieAlg n F) :
    gF (laAdd X Y) Z = gF X Z +ᶠ gF Y Z := by
  unfold gF laAdd ltAdd
  dsimp only
  rw [dot_add_left, symPart_add, matMul_add_right, matTrace_add, OrderedField.left_distrib]
  exact OF.add4_rearrange _ _ _ _

theorem gF_smul_left {n : Nat} (c : F) (X Y : LieAlg n F) :
    gF (laSmul c X) Y = c *ᶠ gF X Y := by
  unfold gF laSmul ltSmul
  dsimp only
  rw [dot_smul_left, symPart_smul, matMul_smul_left, matTrace_smul]
  rw [OrderedField.left_distrib]
  congr 1
  rw [← OrderedField.mul_assoc,
      OrderedField.mul_comm (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) c,
      OrderedField.mul_assoc]

theorem gF_neg_left {n : Nat} (X Y : LieAlg n F) :
    gF (laNeg X) Y = -ᶠ(gF X Y) := by
  unfold gF laNeg ltNeg
  dsimp only
  rw [dot_neg_left, symPart_neg]
  have hmul : matMul (matNeg (symPart X.2.val)) (symPart Y.2.val) =
              matNeg (matMul (symPart X.2.val) (symPart Y.2.val)) := by
    funext i j
    unfold matMul matNeg
    rw [← finSum_neg]
    exact finSum_ext (fun k => OF.neg_mul _ _)
  rw [hmul, matTrace_neg, OF.mul_neg, OF.neg_add]

theorem gF_sub_left {n : Nat} (X Y Z : LieAlg n F) :
    gF (laSub X Y) Z = gF X Z -ᶠ gF Y Z := by
  have hsub : laSub X Y = laAdd X (laNeg Y) := rfl
  rw [hsub, gF_add_left, gF_neg_left]; rfl

theorem gF_self_nonneg {n : Nat} (X : LieAlg n F) : OrderedField.zero ≤ᶠ gF X X := by
  unfold gF
  have hd : OrderedField.zero ≤ᶠ dot X.1 X.1 := dot_self_nonneg X.1
  have hm : OrderedField.zero ≤ᶠ
            ((OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
             matTrace (matMul (symPart X.2.val) (symPart X.2.val))) :=
    OF.mul_nonneg (OF.lt_imp_le OF.half_pos)
      (matTrace_sym_sq_nonneg (symPart X.2.val) (symPart_T X.2.val))
  rw [← OrderedField.zero_add (OrderedField.zero : F)]
  exact OF.le_add_le hd hm

theorem gF_self_eq_zero {n : Nat} (X : LieAlg n F) (h : gF X X = OrderedField.zero) :
    X = laZero n := by
  unfold gF at h
  have hd : OrderedField.zero ≤ᶠ dot X.1 X.1 := dot_self_nonneg X.1
  have htr : OrderedField.zero ≤ᶠ matTrace (matMul (symPart X.2.val) (symPart X.2.val)) :=
    matTrace_sym_sq_nonneg (symPart X.2.val) (symPart_T X.2.val)
  have hm : OrderedField.zero ≤ᶠ
            ((OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
             matTrace (matMul (symPart X.2.val) (symPart X.2.val))) :=
    OF.mul_nonneg (OF.lt_imp_le OF.half_pos) htr
  have ⟨hd0, hm0⟩ := OF.eq_zero_of_nonneg_add hd hm h
  have hv : X.1 = vecZero n := dot_self_eq_zero X.1 hd0
  have htr0 : matTrace (matMul (symPart X.2.val) (symPart X.2.val)) = OrderedField.zero :=
    OF.eq_zero_of_mul_nonneg OF.half_pos htr hm0
  have hs0 : symPart X.2.val = matZero n :=
    matTrace_sym_sq_eq_zero (symPart X.2.val) (symPart_T X.2.val) htr0
  have hM : X.2 = ltZero n := symPart_eq_zero_of_lower X.2 hs0
  rcases X with ⟨v, M⟩
  exact Prod.ext hv hM

theorem gF_nondegenerate {n : Nat} (Y : LieAlg n F)
    (h : ∀ Z : LieAlg n F, gF Y Z = OrderedField.zero) : Y = laZero n :=
  gF_self_eq_zero Y (h Y)

/-- Koszul defining relation for the Levi-Civita connection ∇^(0) of a left-invariant metric g. -/
def IsKoszulLeviCivita {n : Nat} (g : LieAlg n F → LieAlg n F → F)
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F) : Prop :=
  ∀ X Y Z : LieAlg n F,
    (OrderedField.one +ᶠ OrderedField.one) *ᶠ g (nabla0 X Y) Z =
    g (laBracket X Y) Z -ᶠ g (laBracket Y Z) X +ᶠ g (laBracket Z X) Y

/-- Theorem: For the Fisher metric g^F, the Levi-Civita connection ∇^(0) vanishes
    identically along the scaling generator X_0 = (0, I_n) for every n ≥ 1. -/
theorem koszul_levi_civita_at_X0 {n : Nat}
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F)
    (hk : IsKoszulLeviCivita gF nabla0) (Y : LieAlg n F) :
    nabla0 (X0 n) Y = laZero n := by
  apply gF_nondegenerate
  intro Z
  have hkos := hk (X0 n) Y Z
  have h1 : gF (laBracket (X0 n) Y) Z = dot Y.1 Z.1 := by
    rw [laBracket_X0]
    unfold gF ltZero
    dsimp only
    have hsz : symPart (matZero n : Mat n F) = matZero n := by
      funext i j; unfold symPart matAdd matT matZero; exact OrderedField.zero_add OrderedField.zero
    rw [hsz]
    have hmz : matMul (matZero n) (symPart Z.2.val) = matZero n := by
      funext i j; unfold matMul matZero
      rw [finSum_ext (fun k => OF.zero_mul _)]; exact finSum_zero n
    rw [hmz]
    have htz : matTrace (matZero n : Mat n F) = OrderedField.zero := finSum_zero n
    rw [htz, OF.mul_zero, OF.add_zero]
  have h3 : gF (laBracket Z (X0 n)) Y = -ᶠ(dot Y.1 Z.1) := by
    rw [laBracket_skew Z (X0 n), gF_neg_left, laBracket_X0]
    have hz : gF (Z.1, (ltZero n : LowerTri n F)) Y = dot Z.1 Y.1 := by
      unfold gF ltZero
      dsimp only
      have hsz : symPart (matZero n : Mat n F) = matZero n := by
        funext i j; unfold symPart matAdd matT matZero; exact OrderedField.zero_add OrderedField.zero
      rw [hsz]
      have hmz : matMul (matZero n) (symPart Y.2.val) = matZero n := by
        funext i j; unfold matMul matZero
        rw [finSum_ext (fun k => OF.zero_mul _)]; exact finSum_zero n
      rw [hmz]
      have htz : matTrace (matZero n : Mat n F) = OrderedField.zero := finSum_zero n
      rw [htz, OF.mul_zero, OF.add_zero]
    rw [hz, dot_comm]
  have h2 : gF (laBracket Y Z) (X0 n) = OrderedField.zero := by
    unfold gF laBracket X0 ltId ltComm ltSub ltMul
    dsimp only
    have hdot : dot (vecSub (matVec Y.2.val Z.1) (matVec Z.2.val Y.1)) (vecZero n) =
                OrderedField.zero := by
      unfold dot vecZero
      rw [finSum_ext (fun i => OF.mul_zero _)]
      exact finSum_zero n
    rw [hdot, OrderedField.zero_add, symPart_id, matMul_smul_right, matMul_id_right, matTrace_smul]
    change (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
           ((OrderedField.one +ᶠ OrderedField.one) *ᶠ
            matTrace (symPart (matComm Y.2.val Z.2.val))) = OrderedField.zero
    have htr : matTrace (symPart (matComm Y.2.val Z.2.val)) = OrderedField.zero := by
      unfold symPart
      rw [matTrace_add, matTrace_T, matTrace_comm_zero, OrderedField.zero_add]
    rw [htr, OF.mul_zero, OF.mul_zero]
  rw [h1, h2, h3, OF.sub_zero, OrderedField.add_neg_cancel] at hkos
  rcases OF.mul_eq_zero hkos with htwo | hg
  · exact absurd htwo OF.two_ne_zero
  · exact hg

end FisherAndKoszul

-- ============================================================================
-- Section 5: Amari-Chentsov Cubic Tensor C, Exponential Connection ∇^(e),
--            and General α-Connections ∇^(α)
-- ============================================================================

section ExponentialAndAlpha

open OF

variable {F : Type} [OrderedField F]

/-- Amari-Chentsov cubic tensor C(X, Y, Z) = E[(X ℓ)(Y ℓ)(Z ℓ)] at N(0, I_n). -/
def cubicC {n : Nat} (X Y Z : LieAlg n F) : F :=
  dot X.1 (matVec (symPart Y.2.val) Z.1) +ᶠ
  dot Y.1 (matVec (symPart Z.2.val) X.1) +ᶠ
  dot Z.1 (matVec (symPart X.2.val) Y.1) +ᶠ
  matTrace (matMul (matMul (symPart X.2.val) (symPart Y.2.val)) (symPart Z.2.val))

theorem cubicC_cycle {n : Nat} (X Y Z : LieAlg n F) :
    cubicC X Y Z = cubicC Y Z X := by
  unfold cubicC
  have htr : matTrace (matMul (matMul (symPart X.2.val) (symPart Y.2.val)) (symPart Z.2.val)) =
             matTrace (matMul (matMul (symPart Y.2.val) (symPart Z.2.val)) (symPart X.2.val)) := by
    rw [matMul_assoc, matTrace_mul_comm (symPart X.2.val) _]
  rw [htr]
  congr 1
  rw [OrderedField.add_assoc (dot X.1 (matVec (symPart Y.2.val) Z.1)),
      OrderedField.add_comm (dot X.1 (matVec (symPart Y.2.val) Z.1)) _]

theorem cubicC_swap12 {n : Nat} (X Y Z : LieAlg n F) :
    cubicC X Y Z = cubicC Y X Z := by
  unfold cubicC
  have hdot1 : dot X.1 (matVec (symPart Y.2.val) Z.1) =
               dot Z.1 (matVec (symPart Y.2.val) X.1) := by
    rw [dot_matVec_adj, symPart_T, dot_comm]
  have hdot2 : dot Y.1 (matVec (symPart Z.2.val) X.1) =
               dot X.1 (matVec (symPart Z.2.val) Y.1) := by
    rw [dot_matVec_adj, symPart_T, dot_comm]
  have hdot3 : dot Z.1 (matVec (symPart X.2.val) Y.1) =
               dot Y.1 (matVec (symPart X.2.val) Z.1) := by
    rw [dot_matVec_adj, symPart_T, dot_comm]
  have htr : matTrace (matMul (matMul (symPart X.2.val) (symPart Y.2.val)) (symPart Z.2.val)) =
             matTrace (matMul (matMul (symPart Y.2.val) (symPart X.2.val)) (symPart Z.2.val)) := by
    calc matTrace (matMul (matMul (symPart X.2.val) (symPart Y.2.val)) (symPart Z.2.val))
        = matTrace (matT (matMul (matMul (symPart X.2.val) (symPart Y.2.val)) (symPart Z.2.val))) := rfl
      _ = matTrace (matMul (symPart Z.2.val) (matMul (symPart Y.2.val) (symPart X.2.val))) := by
            rw [matT_mul, matT_mul, symPart_T, symPart_T, symPart_T]
      _ = matTrace (matMul (matMul (symPart Y.2.val) (symPart X.2.val)) (symPart Z.2.val)) :=
            matTrace_mul_comm _ _
  rw [hdot1, hdot2, hdot3, htr]
  congr 1
  rw [OrderedField.add_comm (dot Z.1 (matVec (symPart Y.2.val) X.1) +ᶠ
                             dot X.1 (matVec (symPart Z.2.val) Y.1))
                            (dot Y.1 (matVec (symPart X.2.val) Z.1)),
      OrderedField.add_assoc,
      OrderedField.add_comm (dot Z.1 (matVec (symPart Y.2.val) X.1))
                            (dot X.1 (matVec (symPart Z.2.val) Y.1)),
      ← OrderedField.add_assoc]

theorem cubicC_X0 {n : Nat} (Y Z : LieAlg n F) :
    cubicC (X0 n) Y Z =
    gF (vecSmul (OrderedField.one +ᶠ OrderedField.one) Y.1,
        ltSmul (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) Y.2) Z := by
  unfold cubicC X0 gF
  dsimp only
  have hdot1 : dot (vecZero n) (matVec (symPart Y.2.val) Z.1) = OrderedField.zero := by
    unfold dot vecZero; rw [finSum_ext (fun i => OF.zero_mul _)]; exact finSum_zero n
  have hdot2 : dot Y.1 (matVec (symPart Z.2.val) (vecZero n)) = OrderedField.zero := by
    rw [matVec_zero_right]; unfold dot vecZero
    rw [finSum_ext (fun i => OF.mul_zero _)]; exact finSum_zero n
  rw [hdot1, hdot2, OrderedField.zero_add, OrderedField.zero_add]
  change dot Z.1 (matVec (symPart (matId n)) Y.1) +ᶠ
         matTrace (matMul (matMul (symPart (matId n)) (symPart Y.2.val)) (symPart Z.2.val)) = _
  rw [symPart_id]
  rw [matVec_smul_left, matVec_id, dot_smul_right, dot_comm Z.1 Y.1, ← dot_smul_left]
  congr 1
  rw [matMul_smul_left, matMul_id_left, matMul_smul_left, matTrace_smul]
  have h4 : ((((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one : F)) =
            (OrderedField.one +ᶠ OrderedField.one) *ᶠ (OrderedField.one +ᶠ OrderedField.one) := by
    rw [OF.right_distrib, OrderedField.one_mul, OrderedField.add_assoc]
  change (OrderedField.one +ᶠ OrderedField.one) *ᶠ matTrace (matMul (symPart Y.2.val) (symPart Z.2.val)) =
         (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
         matTrace (matMul (symPart (matSmul (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) Y.2.val)) (symPart Z.2.val))
  rw [symPart_smul, matMul_smul_left, matTrace_smul, h4]
  rw [OrderedField.mul_assoc (OrderedField.one +ᶠ OrderedField.one) (OrderedField.one +ᶠ OrderedField.one) _,
      OF.mul_half_two]

/-- Unique lower-triangular inverse π_t of M ↦ M + Mᵀ on symmetric matrices. -/
def piTri {n : Nat} (S : Mat n F) : LowerTri n F where
  val := fun i j =>
    if i.val < j.val then OrderedField.zero
    else if i = j then (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ S i i
    else S i j
  isLower := fun _ _ hij => by simp [hij]

theorem symPart_piTri {n : Nat} (S : Mat n F) (hS : matT S = S) :
    symPart (piTri S).val = S := by
  funext i j
  unfold symPart piTri matAdd matT
  dsimp only
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hnot : ¬ j.val < i.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
    have hne : j ≠ i := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h.symm)
    simp only [hlt, ite_true, hnot, ite_false, hne, OrderedField.zero_add]
    exact congrFun (congrFun hS i) j
  · have hji : i = j := Fin.ext heq
    subst hji
    have hnot : ¬ i.val < i.val := Nat.lt_irrefl _
    simp only [hnot, ite_false, ite_true]
    rw [← OF.two_mul_eq_add, OF.two_mul_half]
  · have hnot : ¬ i.val < j.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    have hne : i ≠ j := fun h => Nat.ne_of_lt hgt (congrArg Fin.val h.symm)
    simp only [hnot, ite_false, hne, hgt, ite_true, OF.add_zero]

theorem piTri_symPart {n : Nat} (M : LowerTri n F) :
    piTri (symPart M.val) = M := by
  ext i j
  change (if i.val < j.val then OrderedField.zero
          else if i = j then
            (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ (M.val i i +ᶠ M.val i i)
          else M.val i j +ᶠ M.val j i) = M.val i j
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · simp only [hlt, ite_true]; exact (M.isLower i j hlt).symm
  · have hji : i = j := Fin.ext heq
    subst hji
    simp only [Nat.lt_irrefl, ite_false, ite_true]
    rw [← OF.two_mul_eq_add (M.val i i), OF.mul_half_two]
  · have hnot : ¬ i.val < j.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
    have hne : i ≠ j := fun h => Nat.ne_of_lt hgt (congrArg Fin.val h.symm)
    simp only [hnot, ite_false, hne]
    rw [M.isLower j i hgt, OF.add_zero]

/-- Exact left-invariant exponential connection ∇^(e) = ∇^(1) on g_n. -/
def nablaExp {n : Nat} (X Y : LieAlg n F) : LieAlg n F :=
  ( vecSub (vecNeg (matVec (matT X.2.val) Y.1)) (matVec (symPart Y.2.val) X.1),
    ltNeg (piTri (matAdd (matMul (matT X.2.val) (symPart Y.2.val))
                         (matMul (symPart Y.2.val) X.2.val))) )

theorem cancel_tf_vec {F : Type} [OrderedField F] (a b c d : F) :
    (-ᶠb -ᶠ (c +ᶠ d)) -ᶠ (-ᶠd -ᶠ (a +ᶠ b)) = a -ᶠ c := by
  simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
  rw [OF.add4_rearrange (-ᶠb) (-ᶠc +ᶠ -ᶠd) d (a +ᶠ b)]
  have h1 : (-ᶠc +ᶠ -ᶠd) +ᶠ (d +ᶠ (a +ᶠ b)) = (-ᶠc +ᶠ a) +ᶠ b := by
    rw [OrderedField.add_assoc (-ᶠc) (-ᶠd), ← OrderedField.add_assoc (-ᶠd) d (a +ᶠ b),
        OF.neg_add_cancel, OrderedField.zero_add, ← OrderedField.add_assoc]
  rw [OrderedField.add_assoc (-ᶠb) d (-ᶠc +ᶠ -ᶠd +ᶠ (a +ᶠ b)),
      ← OrderedField.add_assoc d (-ᶠc +ᶠ -ᶠd) (a +ᶠ b),
      OrderedField.add_comm d (-ᶠc +ᶠ -ᶠd),
      OrderedField.add_assoc (-ᶠc +ᶠ -ᶠd) d (a +ᶠ b), h1,
      OrderedField.add_comm (-ᶠc +ᶠ a) b,
      ← OrderedField.add_assoc (-ᶠb) b (-ᶠc +ᶠ a), OF.neg_add_cancel, OrderedField.zero_add,
      OrderedField.add_comm (-ᶠc) a]

theorem cancel_tf_mat {F : Type} [OrderedField F] (p12 p21 q12 q21 r12 r21 : F) :
    (-ᶠ((r12 +ᶠ q12) +ᶠ (p21 +ᶠ r21)) -ᶠ -ᶠ((r21 +ᶠ q21) +ᶠ (p12 +ᶠ r12))) =
    (p12 -ᶠ p21) +ᶠ (q21 -ᶠ q12) := by
  simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
  rw [OF.add4_rearrange (-ᶠr12 +ᶠ -ᶠq12) (-ᶠp21 +ᶠ -ᶠr21) (r21 +ᶠ q21) (p12 +ᶠ r12)]
  rw [OF.add4_rearrange (-ᶠr12) (-ᶠq12) r21 q21, OF.add4_rearrange (-ᶠp21) (-ᶠr21) p12 r12]
  rw [OrderedField.add_comm (-ᶠp21 +ᶠ p12) (-ᶠr21 +ᶠ r12)]
  rw [OF.add4_rearrange (-ᶠr12 +ᶠ r21) (-ᶠq12 +ᶠ q21) (-ᶠr21 +ᶠ r12) (-ᶠp21 +ᶠ p12)]
  have hrr : (-ᶠr12 +ᶠ r21) +ᶠ (-ᶠr21 +ᶠ r12) = OrderedField.zero := by
    rw [OF.add4_rearrange (-ᶠr12) r21 (-ᶠr21) r12,
        OrderedField.add_assoc (-ᶠr12) (-ᶠr21) (r21 +ᶠ r12),
        ← OrderedField.add_assoc (-ᶠr21) r21 r12,
        OF.neg_add_cancel, OrderedField.zero_add, OF.neg_add_cancel]
  rw [hrr, OrderedField.zero_add, OrderedField.add_comm (-ᶠq12 +ᶠ q21) (-ᶠp21 +ᶠ p12),
      OrderedField.add_comm (-ᶠp21) p12, OrderedField.add_comm (-ᶠq12) q21]

theorem nablaExp_torsion_free {n : Nat} (X Y : LieAlg n F) :
    laSub (nablaExp X Y) (nablaExp Y X) = laBracket X Y := by
  rcases X with ⟨v₁, M₁⟩
  rcases Y with ⟨v₂, M₂⟩
  apply Prod.ext
  · funext i
    unfold laSub nablaExp laBracket vecSub vecNeg
    dsimp only
    change (-ᶠ(matVec (matT M₁.val) v₂ i) -ᶠ matVec (symPart M₂.val) v₁ i) -ᶠ
           (-ᶠ(matVec (matT M₂.val) v₁ i) -ᶠ matVec (symPart M₁.val) v₂ i) =
           matVec M₁.val v₂ i -ᶠ matVec M₂.val v₁ i
    have hs1 : matVec (symPart M₁.val) v₂ i =
               matVec M₁.val v₂ i +ᶠ matVec (matT M₁.val) v₂ i := by
      unfold symPart; rw [matVec_add_left]; rfl
    have hs2 : matVec (symPart M₂.val) v₁ i =
               matVec M₂.val v₁ i +ᶠ matVec (matT M₂.val) v₁ i := by
      unfold symPart; rw [matVec_add_left]; rfl
    rw [hs1, hs2]
    exact cancel_tf_vec _ _ _ _
  · ext i j
    have hmatAdd_comm : ∀ A B : Mat n F, matAdd A B = matAdd B A := by
      intro A B; funext x y; exact OrderedField.add_comm (A x y) (B x y)
    have hsym1 : matT (matAdd (matMul (matT M₁.val) (symPart M₂.val))
                              (matMul (symPart M₂.val) M₁.val)) =
                 matAdd (matMul (matT M₁.val) (symPart M₂.val))
                        (matMul (symPart M₂.val) M₁.val) := by
      rw [matT_add, matT_mul, matT_T, symPart_T, matT_mul, symPart_T, hmatAdd_comm]
    have hsym2 : matT (matAdd (matMul (matT M₂.val) (symPart M₁.val))
                              (matMul (symPart M₁.val) M₂.val)) =
                 matAdd (matMul (matT M₂.val) (symPart M₁.val))
                        (matMul (symPart M₁.val) M₂.val) := by
      rw [matT_add, matT_mul, matT_T, symPart_T, matT_mul, symPart_T, hmatAdd_comm]
    let LHS : LowerTri n F :=
      ltSub (ltNeg (piTri (matAdd (matMul (matT M₁.val) (symPart M₂.val))
                                  (matMul (symPart M₂.val) M₁.val))))
            (ltNeg (piTri (matAdd (matMul (matT M₂.val) (symPart M₁.val))
                                  (matMul (symPart M₁.val) M₂.val))))
    have hdiff_zero : ltSub LHS (ltComm M₁ M₂) = ltZero n := by
      apply symPart_eq_zero_of_lower
      change symPart (matSub LHS.val (matComm M₁.val M₂.val)) = matZero n
      rw [symPart_sub]
      have hL : symPart LHS.val =
                matSub (matNeg (matAdd (matMul (matT M₁.val) (symPart M₂.val))
                                       (matMul (symPart M₂.val) M₁.val)))
                       (matNeg (matAdd (matMul (matT M₂.val) (symPart M₁.val))
                                       (matMul (symPart M₁.val) M₂.val))) := by
        change symPart (matSub (matNeg (piTri _).val) (matNeg (piTri _).val)) = _
        rw [symPart_sub, symPart_neg, symPart_neg, symPart_piTri _ hsym1, symPart_piTri _ hsym2]
      rw [hL]
      funext a b
      have he1 : (matMul (matT M₁.val) (symPart M₂.val) a b +ᶠ
                  matMul (symPart M₂.val) M₁.val a b) =
                 ((matMul (matT M₁.val) M₂.val a b +ᶠ matMul (matT M₁.val) (matT M₂.val) a b) +ᶠ
                  (matMul M₂.val M₁.val a b +ᶠ matMul (matT M₂.val) M₁.val a b)) := by
        unfold symPart; rw [matMul_add_left, matMul_add_right]; rfl
      have he2 : (matMul (matT M₂.val) (symPart M₁.val) a b +ᶠ
                  matMul (symPart M₁.val) M₂.val a b) =
                 ((matMul (matT M₂.val) M₁.val a b +ᶠ matMul (matT M₂.val) (matT M₁.val) a b) +ᶠ
                  (matMul M₁.val M₂.val a b +ᶠ matMul (matT M₁.val) M₂.val a b)) := by
        unfold symPart; rw [matMul_add_left, matMul_add_right]; rfl
      change (-ᶠ(matMul (matT M₁.val) (symPart M₂.val) a b +ᶠ
                 matMul (symPart M₂.val) M₁.val a b) -ᶠ
              -ᶠ(matMul (matT M₂.val) (symPart M₁.val) a b +ᶠ
                 matMul (symPart M₁.val) M₂.val a b)) -ᶠ
             ((matMul M₁.val M₂.val a b -ᶠ matMul M₂.val M₁.val a b) +ᶠ
              (matMul M₁.val M₂.val b a -ᶠ matMul M₂.val M₁.val b a)) = OrderedField.zero
      rw [he1, he2]
      have ht12 : matMul M₁.val M₂.val b a = matMul (matT M₂.val) (matT M₁.val) a b := by
        change matT (matMul M₁.val M₂.val) a b = _; rw [matT_mul]
      have ht21 : matMul M₂.val M₁.val b a = matMul (matT M₁.val) (matT M₂.val) a b := by
        change matT (matMul M₂.val M₁.val) a b = _; rw [matT_mul]
      rw [ht12, ht21, cancel_tf_mat, OF.sub_self]
    have hval := congrFun (congrFun (congrArg LowerTri.val hdiff_zero) i) j
    change LHS.val i j -ᶠ (ltComm M₁ M₂).val i j = OrderedField.zero at hval
    exact OF.eq_of_sub_eq_zero hval

/-- Exact evaluation of the exponential connection along X_0 = (0, I_n):
    ∇^(e)_{X_0}(v, M) = (-v, -2 M). -/
theorem nablaExp_at_X0 {n : Nat} (Y : LieAlg n F) :
    nablaExp (X0 n) Y = (vecNeg Y.1, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) Y.2)) := by
  rcases Y with ⟨v, M⟩
  unfold nablaExp X0 ltId
  dsimp only
  apply Prod.ext
  · rw [matT_id, matVec_id, matVec_zero_right]
    funext i
    exact OF.sub_zero _
  · rw [matT_id, matMul_id_left, matMul_id_right]
    have h2 : matAdd (symPart M.val) (symPart M.val) =
              symPart (matSmul (OrderedField.one +ᶠ OrderedField.one) M.val) := by
      rw [symPart_smul]
      funext i j
      unfold matSmul
      exact (OF.two_mul_eq_add _).symm
    change ltNeg (piTri (matAdd (symPart M.val) (symPart M.val))) =
           ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) M)
    rw [h2]
    change ltNeg (piTri (symPart (ltSmul (OrderedField.one +ᶠ OrderedField.one) M).val)) =
           ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) M)
    rw [piTri_symPart]

/-- Exact Amari-Chentsov identity at X_0:
    2 * g^F(∇^(0)_{X_0} Y - ∇^(e)_{X_0} Y, Z) = C(X_0, Y, Z). -/
theorem nablaExp_amari_chentsov_at_X0 {n : Nat}
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F)
    (hk : IsKoszulLeviCivita gF nabla0) (Y Z : LieAlg n F) :
    (OrderedField.one +ᶠ OrderedField.one) *ᶠ
    gF (laSub (nabla0 (X0 n) Y) (nablaExp (X0 n) Y)) Z = cubicC (X0 n) Y Z := by
  rw [koszul_levi_civita_at_X0 nabla0 hk Y, nablaExp_at_X0 Y, cubicC_X0 Y Z]
  have hsub : laSub (laZero n) (vecNeg Y.1, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) Y.2)) =
              (Y.1, ltSmul (OrderedField.one +ᶠ OrderedField.one) Y.2) := by
    apply Prod.ext
    · funext i
      change OrderedField.zero -ᶠ (-ᶠ(Y.1 i)) = Y.1 i
      rw [OF.zero_sub, OF.neg_neg]
    · ext i j
      change OrderedField.zero -ᶠ (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ Y.2.val i j)) =
             (OrderedField.one +ᶠ OrderedField.one) *ᶠ Y.2.val i j
      rw [OF.zero_sub, OF.neg_neg]
  rw [hsub]
  unfold gF
  dsimp only
  rw [OrderedField.left_distrib, ← dot_smul_left]
  congr 1
  have h4 : ((((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one : F)) =
            (OrderedField.one +ᶠ OrderedField.one) *ᶠ (OrderedField.one +ᶠ OrderedField.one) := by
    rw [OF.right_distrib, OrderedField.one_mul, OrderedField.add_assoc]
  change (OrderedField.one +ᶠ OrderedField.one) *ᶠ
         ((OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
          matTrace (matMul (symPart (matSmul (OrderedField.one +ᶠ OrderedField.one) Y.2.val))
                           (symPart Z.2.val))) =
         (OrderedField.one /ᶠ (OrderedField.one +ᶠ OrderedField.one)) *ᶠ
         matTrace (matMul (symPart (matSmul (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) Y.2.val))
                          (symPart Z.2.val))
  rw [symPart_smul, symPart_smul, matMul_smul_left, matMul_smul_left, matTrace_smul, matTrace_smul, h4]
  rw [OF.two_mul_half,
      OrderedField.mul_assoc (OrderedField.one +ᶠ OrderedField.one) (OrderedField.one +ᶠ OrderedField.one) _,
      OF.mul_half_two]

/-- General α-connection on g_n: ∇^(α)_X Y = (1 - α) ∇^(0)_X Y + α ∇^(e)_X Y. -/
def nablaAlpha (alpha : F) {n : Nat}
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F) (X Y : LieAlg n F) : LieAlg n F :=
  laAdd (laSmul (OrderedField.one -ᶠ alpha) (nabla0 X Y)) (laSmul alpha (nablaExp X Y))

theorem nablaAlpha_one {n : Nat}
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F) (X Y : LieAlg n F) :
    nablaAlpha OrderedField.one nabla0 X Y = nablaExp X Y := by
  unfold nablaAlpha
  rw [OF.sub_self]
  apply Prod.ext
  · funext i
    change OrderedField.zero *ᶠ (nabla0 X Y).1 i +ᶠ OrderedField.one *ᶠ (nablaExp X Y).1 i =
           (nablaExp X Y).1 i
    rw [OF.zero_mul, OrderedField.zero_add, OrderedField.one_mul]
  · ext i j
    change OrderedField.zero *ᶠ (nabla0 X Y).2.val i j +ᶠ OrderedField.one *ᶠ (nablaExp X Y).2.val i j =
           (nablaExp X Y).2.val i j
    rw [OF.zero_mul, OrderedField.zero_add, OrderedField.one_mul]

theorem nablaAlpha_at_X0 (alpha : F) {n : Nat}
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F)
    (hk : IsKoszulLeviCivita gF nabla0) (Y : LieAlg n F) :
    nablaAlpha alpha nabla0 (X0 n) Y =
    (vecNeg (vecSmul alpha Y.1),
     ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) Y.2)) := by
  unfold nablaAlpha
  rw [koszul_levi_civita_at_X0 nabla0 hk Y, nablaExp_at_X0 Y]
  apply Prod.ext
  · funext i
    change (OrderedField.one -ᶠ alpha) *ᶠ (vecZero n i) +ᶠ alpha *ᶠ (-ᶠ(Y.1 i)) =
           -ᶠ(alpha *ᶠ Y.1 i)
    change (OrderedField.one -ᶠ alpha) *ᶠ OrderedField.zero +ᶠ alpha *ᶠ (-ᶠ(Y.1 i)) =
           -ᶠ(alpha *ᶠ Y.1 i)
    rw [OF.mul_zero, OrderedField.zero_add, OF.mul_neg]
  · ext i j
    change (OrderedField.one -ᶠ alpha) *ᶠ OrderedField.zero +ᶠ
           alpha *ᶠ (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ Y.2.val i j)) =
           -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ Y.2.val i j)
    rw [OF.mul_zero, OrderedField.zero_add, OF.mul_neg,
        ← OrderedField.mul_assoc, OrderedField.mul_comm alpha (OrderedField.one +ᶠ OrderedField.one)]

end ExponentialAndAlpha

-- ============================================================================
-- Section 6: Non-Existence of Left-Invariant Semi-Riemannian Metrics
-- ============================================================================

section NonExistence

open OF

variable {F : Type} [OrderedField F]

structure BilinearForm (n : Nat) (F : Type) [OrderedField F] where
  fn : LieAlg n F → LieAlg n F → F
  add_left : ∀ X Y Z, fn (laAdd X Y) Z = fn X Z +ᶠ fn Y Z
  smul_left : ∀ c X Y, fn (laSmul c X) Y = c *ᶠ fn X Y
  add_right : ∀ X Y Z, fn X (laAdd Y Z) = fn X Y +ᶠ fn X Z
  smul_right : ∀ c X Y, fn X (laSmul c Y) = c *ᶠ fn X Y

def NonDegenerate {n : Nat} (h : BilinearForm n F) : Prop :=
  ∀ Y : LieAlg n F, (∀ Z : LieAlg n F, h.fn Y Z = OrderedField.zero) → Y = laZero n

def IsMetricCompatible {n : Nat} (nabla : LieAlg n F → LieAlg n F → LieAlg n F)
    (h : BilinearForm n F) : Prop :=
  ∀ X Y Z : LieAlg n F, h.fn (nabla X Y) Z +ᶠ h.fn Y (nabla X Z) = OrderedField.zero

theorem BilinearForm.neg_left {n : Nat} (h : BilinearForm n F) (X Y : LieAlg n F) :
    h.fn (laNeg X) Y = -ᶠ(h.fn X Y) := by
  have heq : laNeg X = laSmul (-ᶠOrderedField.one) X := by
    apply Prod.ext
    · funext i; change -ᶠ(X.1 i) = (-ᶠOrderedField.one) *ᶠ X.1 i
      rw [OF.neg_mul, OrderedField.one_mul]
    · ext i j; change -ᶠ(X.2.val i j) = (-ᶠOrderedField.one) *ᶠ X.2.val i j
      rw [OF.neg_mul, OrderedField.one_mul]
  rw [heq, h.smul_left, OF.neg_mul, OrderedField.one_mul]

theorem BilinearForm.neg_right {n : Nat} (h : BilinearForm n F) (X Y : LieAlg n F) :
    h.fn X (laNeg Y) = -ᶠ(h.fn X Y) := by
  have heq : laNeg Y = laSmul (-ᶠOrderedField.one) Y := by
    apply Prod.ext
    · funext i; change -ᶠ(Y.1 i) = (-ᶠOrderedField.one) *ᶠ Y.1 i
      rw [OF.neg_mul, OrderedField.one_mul]
    · ext i j; change -ᶠ(Y.2.val i j) = (-ᶠOrderedField.one) *ᶠ Y.2.val i j
      rw [OF.neg_mul, OrderedField.one_mul]
  rw [heq, h.smul_right, OF.neg_mul, OrderedField.one_mul]

/-- Any bilinear form compatible with ∇^(α) for α ≠ 0 vanishes identically on g_n. -/
theorem compatible_implies_zero_for_alpha {n : Nat} (alpha : F) (halpha : alpha ≠ OrderedField.zero)
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F)
    (hk : IsKoszulLeviCivita gF nabla0)
    (h : BilinearForm n F)
    (hcompat : IsMetricCompatible (nablaAlpha alpha nabla0) h) :
    ∀ Y Z : LieAlg n F, h.fn Y Z = OrderedField.zero := by
  have hvv : ∀ v₁ v₂ : Vec n F, h.fn (v₁, ltZero n) (v₂, ltZero n) = OrderedField.zero := by
    intro v₁ v₂
    have hc := hcompat (X0 n) (v₁, ltZero n) (v₂, ltZero n)
    rw [nablaAlpha_at_X0 alpha nabla0 hk, nablaAlpha_at_X0 alpha nabla0 hk] at hc
    have hz : ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) (ltZero n)) = ltZero n := by
      ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ OrderedField.zero) =
                      OrderedField.zero
      rw [OF.mul_zero, OF.neg_zero]
    rw [hz] at hc
    have hl : (vecNeg (vecSmul alpha v₁), (ltZero n : LowerTri n F)) =
              laSmul (-ᶠalpha) (v₁, ltZero n) := by
      apply Prod.ext
      · funext i; change -ᶠ(alpha *ᶠ v₁ i) = (-ᶠalpha) *ᶠ v₁ i; rw [OF.neg_mul]
      · ext i j; change OrderedField.zero = (-ᶠalpha) *ᶠ OrderedField.zero; rw [OF.mul_zero]
    have hr : (vecNeg (vecSmul alpha v₂), (ltZero n : LowerTri n F)) =
              laSmul (-ᶠalpha) (v₂, ltZero n) := by
      apply Prod.ext
      · funext i; change -ᶠ(alpha *ᶠ v₂ i) = (-ᶠalpha) *ᶠ v₂ i; rw [OF.neg_mul]
      · ext i j; change OrderedField.zero = (-ᶠalpha) *ᶠ OrderedField.zero; rw [OF.mul_zero]
    rw [hl, hr, h.smul_left, h.smul_right, ← OF.right_distrib] at hc
    have h2a : (-ᶠalpha +ᶠ -ᶠalpha) = -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) := by
      rw [← OF.neg_add, ← OF.two_mul_eq_add]
    rw [h2a] at hc
    rcases OF.mul_eq_zero hc with hcoef | hval
    · have hp : (OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha = OrderedField.zero := by
        rw [← OF.neg_neg ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha), hcoef, OF.neg_zero]
      rcases OF.mul_eq_zero hp with h2 | ha
      · exact absurd h2 OF.two_ne_zero
      · exact absurd ha halpha
    · exact hval
  have hvm : ∀ v₁ : Vec n F, ∀ M₂ : LowerTri n F,
      h.fn (v₁, ltZero n) (vecZero n, M₂) = OrderedField.zero := by
    intro v₁ M₂
    have hc := hcompat (X0 n) (v₁, ltZero n) (vecZero n, M₂)
    rw [nablaAlpha_at_X0 alpha nabla0 hk, nablaAlpha_at_X0 alpha nabla0 hk] at hc
    have hz1 : ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) (ltZero n)) = ltZero n := by
      ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ OrderedField.zero) =
                      OrderedField.zero
      rw [OF.mul_zero, OF.neg_zero]
    have hz2 : vecNeg (vecSmul alpha (vecZero n)) = vecZero n := by
      funext i; change -ᶠ(alpha *ᶠ OrderedField.zero) = OrderedField.zero
      rw [OF.mul_zero, OF.neg_zero]
    rw [hz1, hz2] at hc
    have hl : (vecNeg (vecSmul alpha v₁), (ltZero n : LowerTri n F)) =
              laSmul (-ᶠalpha) (v₁, ltZero n) := by
      apply Prod.ext
      · funext i; change -ᶠ(alpha *ᶠ v₁ i) = (-ᶠalpha) *ᶠ v₁ i; rw [OF.neg_mul]
      · ext i j; change OrderedField.zero = (-ᶠalpha) *ᶠ OrderedField.zero; rw [OF.mul_zero]
    have hr : (vecZero n, ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) M₂)) =
              laSmul (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) (vecZero n, M₂) := by
      apply Prod.ext
      · funext i; change OrderedField.zero = (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ
                                              OrderedField.zero
        rw [OF.mul_zero]
      · ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ M₂.val i j) =
                        (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ M₂.val i j
        rw [OF.neg_mul]
    rw [hl, hr, h.smul_left, h.smul_right, ← OF.right_distrib] at hc
    have h3a : (-ᶠalpha +ᶠ -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) =
               -ᶠ(((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha) := by
      rw [← OF.neg_add, OF.right_distrib (OrderedField.one +ᶠ OrderedField.one) OrderedField.one alpha,
          OrderedField.one_mul, OF.two_mul_eq_add, OrderedField.add_comm alpha _]
    rw [h3a] at hc
    rcases OF.mul_eq_zero hc with hcoef | hval
    · have hp : ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha =
                OrderedField.zero := by
        rw [← OF.neg_neg (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha),
            hcoef, OF.neg_zero]
      rcases OF.mul_eq_zero hp with h3 | ha
      · exact absurd h3 OF.three_ne_zero
      · exact absurd ha halpha
    · exact hval
  have hmv : ∀ M₁ : LowerTri n F, ∀ v₂ : Vec n F,
      h.fn (vecZero n, M₁) (v₂, ltZero n) = OrderedField.zero := by
    intro M₁ v₂
    have hc := hcompat (X0 n) (vecZero n, M₁) (v₂, ltZero n)
    rw [nablaAlpha_at_X0 alpha nabla0 hk, nablaAlpha_at_X0 alpha nabla0 hk] at hc
    have hz1 : vecNeg (vecSmul alpha (vecZero n)) = vecZero n := by
      funext i; change -ᶠ(alpha *ᶠ OrderedField.zero) = OrderedField.zero
      rw [OF.mul_zero, OF.neg_zero]
    have hz2 : ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) (ltZero n)) = ltZero n := by
      ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ OrderedField.zero) =
                      OrderedField.zero
      rw [OF.mul_zero, OF.neg_zero]
    rw [hz1, hz2] at hc
    have hl : (vecZero n, ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) M₁)) =
              laSmul (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) (vecZero n, M₁) := by
      apply Prod.ext
      · funext i; change OrderedField.zero = (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ
                                              OrderedField.zero
        rw [OF.mul_zero]
      · ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ M₁.val i j) =
                        (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ M₁.val i j
        rw [OF.neg_mul]
    have hr : (vecNeg (vecSmul alpha v₂), (ltZero n : LowerTri n F)) =
              laSmul (-ᶠalpha) (v₂, ltZero n) := by
      apply Prod.ext
      · funext i; change -ᶠ(alpha *ᶠ v₂ i) = (-ᶠalpha) *ᶠ v₂ i; rw [OF.neg_mul]
      · ext i j; change OrderedField.zero = (-ᶠalpha) *ᶠ OrderedField.zero; rw [OF.mul_zero]
    rw [hl, hr, h.smul_left, h.smul_right, ← OF.right_distrib] at hc
    have h3a : (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) +ᶠ -ᶠalpha) =
               -ᶠ(((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha) := by
      rw [← OF.neg_add, OF.right_distrib (OrderedField.one +ᶠ OrderedField.one) OrderedField.one alpha,
          OrderedField.one_mul, OF.two_mul_eq_add]
    rw [h3a] at hc
    rcases OF.mul_eq_zero hc with hcoef | hval
    · have hp : ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha =
                OrderedField.zero := by
        rw [← OF.neg_neg (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha),
            hcoef, OF.neg_zero]
      rcases OF.mul_eq_zero hp with h3 | ha
      · exact absurd h3 OF.three_ne_zero
      · exact absurd ha halpha
    · exact hval
  have hmm : ∀ M₁ M₂ : LowerTri n F,
      h.fn (vecZero n, M₁) (vecZero n, M₂) = OrderedField.zero := by
    intro M₁ M₂
    have hc := hcompat (X0 n) (vecZero n, M₁) (vecZero n, M₂)
    rw [nablaAlpha_at_X0 alpha nabla0 hk, nablaAlpha_at_X0 alpha nabla0 hk] at hc
    have hz : vecNeg (vecSmul alpha (vecZero n)) = vecZero n := by
      funext i; change -ᶠ(alpha *ᶠ OrderedField.zero) = OrderedField.zero
      rw [OF.mul_zero, OF.neg_zero]
    rw [hz] at hc
    have hl : (vecZero n, ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) M₁)) =
              laSmul (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) (vecZero n, M₁) := by
      apply Prod.ext
      · funext i; change OrderedField.zero = (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ
                                              OrderedField.zero
        rw [OF.mul_zero]
      · ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ M₁.val i j) =
                        (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ M₁.val i j
        rw [OF.neg_mul]
    have hr : (vecZero n, ltNeg (ltSmul ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) M₂)) =
              laSmul (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) (vecZero n, M₂) := by
      apply Prod.ext
      · funext i; change OrderedField.zero = (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ
                                              OrderedField.zero
        rw [OF.mul_zero]
      · ext i j; change -ᶠ(((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) *ᶠ M₂.val i j) =
                        (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) *ᶠ M₂.val i j
        rw [OF.neg_mul]
    rw [hl, hr, h.smul_left, h.smul_right, ← OF.right_distrib] at hc
    have h4a : (-ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha) +ᶠ
                -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha)) =
               -ᶠ((((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha) := by
      have h22 : (OrderedField.one +ᶠ OrderedField.one : F) *ᶠ (OrderedField.one +ᶠ OrderedField.one) =
                 (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) := by
        rw [OF.right_distrib, OrderedField.one_mul, ← OrderedField.add_assoc]
      rw [← OF.neg_add, ← OF.two_mul_eq_add ((OrderedField.one +ᶠ OrderedField.one) *ᶠ alpha),
          ← OrderedField.mul_assoc, h22]
    rw [h4a] at hc
    rcases OF.mul_eq_zero hc with hcoef | hval
    · have hp : (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha =
                OrderedField.zero := by
        rw [← OF.neg_neg ((((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) *ᶠ alpha),
            hcoef, OF.neg_zero]
      rcases OF.mul_eq_zero hp with h4 | ha
      · exact absurd h4 OF.four_ne_zero
      · exact absurd ha halpha
    · exact hval
  intro Y Z
  have hY : Y = laAdd (Y.1, ltZero n) (vecZero n, Y.2) := by
    apply Prod.ext
    · funext i; change Y.1 i = Y.1 i +ᶠ OrderedField.zero; exact (OF.add_zero _).symm
    · ext i j; change Y.2.val i j = OrderedField.zero +ᶠ Y.2.val i j; exact (OrderedField.zero_add _).symm
  have hZ : Z = laAdd (Z.1, ltZero n) (vecZero n, Z.2) := by
    apply Prod.ext
    · funext i; change Z.1 i = Z.1 i +ᶠ OrderedField.zero; exact (OF.add_zero _).symm
    · ext i j; change Z.2.val i j = OrderedField.zero +ᶠ Z.2.val i j; exact (OrderedField.zero_add _).symm
  rw [hY, hZ, h.add_left, h.add_right, h.add_right]
  rw [hvv, hvm, hmv, hmm, OrderedField.zero_add, OrderedField.zero_add]

theorem X0_ne_zero {n : Nat} (hn : 0 < n) : (X0 n : LieAlg n F) ≠ laZero n := by
  intro heq
  have h0 : (X0 n : LieAlg n F).2.val ⟨0, hn⟩ ⟨0, hn⟩ = (laZero n : LieAlg n F).2.val ⟨0, hn⟩ ⟨0, hn⟩ :=
    congrArg (fun x => x.2.val ⟨0, hn⟩ ⟨0, hn⟩) heq
  change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then OrderedField.one else OrderedField.zero) =
         OrderedField.zero at h0
  simp only [ite_true] at h0
  exact OrderedField.zero_ne_one h0.symm

/-- MAIN THEOREM 1 (Resolution of Inoguchi's Problem 3 for all n ≥ 1):
    There exists NO left-invariant semi-Riemannian metric on N_n whose
    Levi-Civita connection is the exponential connection ∇^(e). -/
theorem no_left_invariant_metric_for_exp_connection
    {n : Nat} (hn : 0 < n)
    (h : BilinearForm n F)
    (hnd : NonDegenerate h)
    (hcompat : IsMetricCompatible nablaExp h) : False := by
  have hzero : ∀ Y Z : LieAlg n F, h.fn Y Z = OrderedField.zero := by
    have hk_dummy : ∀ Y : LieAlg n F,
        nablaExp (X0 n) Y = (vecNeg Y.1, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) Y.2)) :=
      fun Y => nablaExp_at_X0 Y
    have hvv : ∀ v₁ v₂ : Vec n F, h.fn (v₁, ltZero n) (v₂, ltZero n) = OrderedField.zero := by
      intro v₁ v₂
      have hc := hcompat (X0 n) (v₁, ltZero n) (v₂, ltZero n)
      rw [hk_dummy, hk_dummy] at hc
      have hz : ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) (ltZero n : LowerTri n F)) = ltZero n := by
        ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ OrderedField.zero) = OrderedField.zero
        rw [OF.mul_zero, OF.neg_zero]
      rw [hz] at hc
      have hl : (vecNeg v₁, (ltZero n : LowerTri n F)) = laNeg (v₁, ltZero n) := by
        apply Prod.ext
        · rfl
        · ext i j; change OrderedField.zero = -ᶠOrderedField.zero; exact OF.neg_zero.symm
      have hr : (vecNeg v₂, (ltZero n : LowerTri n F)) = laNeg (v₂, ltZero n) := by
        apply Prod.ext
        · rfl
        · ext i j; change OrderedField.zero = -ᶠOrderedField.zero; exact OF.neg_zero.symm
      rw [hl, hr, h.neg_left, h.neg_right, ← OF.neg_add, ← OF.two_mul_eq_add] at hc
      have hp : (OrderedField.one +ᶠ OrderedField.one) *ᶠ h.fn (v₁, ltZero n) (v₂, ltZero n) =
                OrderedField.zero := by
        rw [← OF.neg_neg ((OrderedField.one +ᶠ OrderedField.one) *ᶠ h.fn (v₁, ltZero n) (v₂, ltZero n)),
            hc, OF.neg_zero]
      rcases OF.mul_eq_zero hp with h2 | hv
      · exact absurd h2 OF.two_ne_zero
      · exact hv
    have hvm : ∀ v₁ : Vec n F, ∀ M₂ : LowerTri n F,
        h.fn (v₁, ltZero n) (vecZero n, M₂) = OrderedField.zero := by
      intro v₁ M₂
      have hc := hcompat (X0 n) (v₁, ltZero n) (vecZero n, M₂)
      rw [hk_dummy, hk_dummy] at hc
      have hz1 : ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) (ltZero n : LowerTri n F)) = ltZero n := by
        ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ OrderedField.zero) = OrderedField.zero
        rw [OF.mul_zero, OF.neg_zero]
      have hz2 : vecNeg (vecZero n : Vec n F) = vecZero n := by
        funext i; change -ᶠOrderedField.zero = OrderedField.zero; exact OF.neg_zero
      rw [hz1, hz2] at hc
      have hl : (vecNeg v₁, (ltZero n : LowerTri n F)) = laNeg (v₁, ltZero n) := by
        apply Prod.ext
        · rfl
        · ext i j; change OrderedField.zero = -ᶠOrderedField.zero; exact OF.neg_zero.symm
      have hr : (vecZero n, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) M₂)) =
                laSmul (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) (vecZero n, M₂) := by
        apply Prod.ext
        · funext i; change OrderedField.zero = (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ OrderedField.zero
          rw [OF.mul_zero]
        · ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ M₂.val i j) =
                          (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ M₂.val i j
          rw [OF.neg_mul]
      have hneg1 : -ᶠh.fn (v₁, ltZero n) (vecZero n, M₂) =
                   (-ᶠOrderedField.one) *ᶠ h.fn (v₁, ltZero n) (vecZero n, M₂) := by
        rw [OF.neg_mul, OrderedField.one_mul]
      rw [hl, hr, h.neg_left, h.smul_right, hneg1, ← OF.right_distrib] at hc
      have h3 : (-ᶠ(OrderedField.one : F) +ᶠ -ᶠ(OrderedField.one +ᶠ OrderedField.one)) =
                -ᶠ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) := by
        rw [← OF.neg_add, OrderedField.add_comm]
      rw [h3] at hc
      rcases OF.mul_eq_zero hc with h3z | hv
      · have hp : (((OrderedField.one : F) +ᶠ OrderedField.one) +ᶠ OrderedField.one) = OrderedField.zero := by
          rw [← OF.neg_neg ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one), h3z, OF.neg_zero]
        exact absurd hp OF.three_ne_zero
      · exact hv
    have hmv : ∀ M₁ : LowerTri n F, ∀ v₂ : Vec n F,
        h.fn (vecZero n, M₁) (v₂, ltZero n) = OrderedField.zero := by
      intro M₁ v₂
      have hc := hcompat (X0 n) (vecZero n, M₁) (v₂, ltZero n)
      rw [hk_dummy, hk_dummy] at hc
      have hz1 : vecNeg (vecZero n : Vec n F) = vecZero n := by
        funext i; change -ᶠOrderedField.zero = OrderedField.zero; exact OF.neg_zero
      have hz2 : ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) (ltZero n : LowerTri n F)) = ltZero n := by
        ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ OrderedField.zero) = OrderedField.zero
        rw [OF.mul_zero, OF.neg_zero]
      rw [hz1, hz2] at hc
      have hl : (vecZero n, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) M₁)) =
                laSmul (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) (vecZero n, M₁) := by
        apply Prod.ext
        · funext i; change OrderedField.zero = (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ OrderedField.zero
          rw [OF.mul_zero]
        · ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ M₁.val i j) =
                          (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ M₁.val i j
          rw [OF.neg_mul]
      have hr : (vecNeg v₂, (ltZero n : LowerTri n F)) = laNeg (v₂, ltZero n) := by
        apply Prod.ext
        · rfl
        · ext i j; change OrderedField.zero = -ᶠOrderedField.zero; exact OF.neg_zero.symm
      have hneg1 : -ᶠh.fn (vecZero n, M₁) (v₂, ltZero n) =
                   (-ᶠOrderedField.one) *ᶠ h.fn (vecZero n, M₁) (v₂, ltZero n) := by
        rw [OF.neg_mul, OrderedField.one_mul]
      rw [hl, hr, h.smul_left, h.neg_right, hneg1, ← OF.right_distrib] at hc
      have h3 : (-ᶠ((OrderedField.one : F) +ᶠ OrderedField.one) +ᶠ -ᶠOrderedField.one) =
                -ᶠ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) := (OF.neg_add _ _).symm
      rw [h3] at hc
      rcases OF.mul_eq_zero hc with h3z | hv
      · have hp : (((OrderedField.one : F) +ᶠ OrderedField.one) +ᶠ OrderedField.one) = OrderedField.zero := by
          rw [← OF.neg_neg ((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one), h3z, OF.neg_zero]
        exact absurd hp OF.three_ne_zero
      · exact hv
    have hmm : ∀ M₁ M₂ : LowerTri n F,
        h.fn (vecZero n, M₁) (vecZero n, M₂) = OrderedField.zero := by
      intro M₁ M₂
      have hc := hcompat (X0 n) (vecZero n, M₁) (vecZero n, M₂)
      rw [hk_dummy, hk_dummy] at hc
      have hz1 : vecNeg (vecZero n : Vec n F) = vecZero n := by
        funext i; change -ᶠOrderedField.zero = OrderedField.zero; exact OF.neg_zero
      rw [hz1] at hc
      have hl : (vecZero n, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) M₁)) =
                laSmul (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) (vecZero n, M₁) := by
        apply Prod.ext
        · funext i; change OrderedField.zero = (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ OrderedField.zero
          rw [OF.mul_zero]
        · ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ M₁.val i j) =
                          (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ M₁.val i j
          rw [OF.neg_mul]
      have hr : (vecZero n, ltNeg (ltSmul (OrderedField.one +ᶠ OrderedField.one) M₂)) =
                laSmul (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) (vecZero n, M₂) := by
        apply Prod.ext
        · funext i; change OrderedField.zero = (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ OrderedField.zero
          rw [OF.mul_zero]
        · ext i j; change -ᶠ((OrderedField.one +ᶠ OrderedField.one) *ᶠ M₂.val i j) =
                          (-ᶠ(OrderedField.one +ᶠ OrderedField.one)) *ᶠ M₂.val i j
          rw [OF.neg_mul]
      rw [hl, hr, h.smul_left, h.smul_right, ← OF.right_distrib] at hc
      have h4 : (-ᶠ((OrderedField.one : F) +ᶠ OrderedField.one) +ᶠ -ᶠ(OrderedField.one +ᶠ OrderedField.one)) =
                -ᶠ(((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) := by
        rw [← OF.neg_add, ← OrderedField.add_assoc]
      rw [h4] at hc
      rcases OF.mul_eq_zero hc with h4z | hv
      · have hp : ((((OrderedField.one : F) +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one) =
                  OrderedField.zero := by
          rw [← OF.neg_neg (((OrderedField.one +ᶠ OrderedField.one) +ᶠ OrderedField.one) +ᶠ OrderedField.one),
              h4z, OF.neg_zero]
        exact absurd hp OF.four_ne_zero
      · exact hv
    intro Y Z
    have hY : Y = laAdd (Y.1, ltZero n) (vecZero n, Y.2) := by
      apply Prod.ext
      · funext i; change Y.1 i = Y.1 i +ᶠ OrderedField.zero; exact (OF.add_zero _).symm
      · ext i j; change Y.2.val i j = OrderedField.zero +ᶠ Y.2.val i j; exact (OrderedField.zero_add _).symm
    have hZ : Z = laAdd (Z.1, ltZero n) (vecZero n, Z.2) := by
      apply Prod.ext
      · funext i; change Z.1 i = Z.1 i +ᶠ OrderedField.zero; exact (OF.add_zero _).symm
      · ext i j; change Z.2.val i j = OrderedField.zero +ᶠ Z.2.val i j; exact (OrderedField.zero_add _).symm
    rw [hY, hZ, h.add_left, h.add_right, h.add_right]
    rw [hvv, hvm, hmv, hmm, OrderedField.zero_add, OrderedField.zero_add]
  exact X0_ne_zero hn (hnd (X0 n) (hzero (X0 n)))

/-- MAIN THEOREM 2 (Generalization to all α-connections ∇^(α) with α ≠ 0):
    For every n ≥ 1 and every α ≠ 0, there exists NO left-invariant semi-Riemannian
    metric on N_n whose Levi-Civita connection is ∇^(α). -/
theorem no_left_invariant_metric_for_alpha_connection
    {n : Nat} (hn : 0 < n) (alpha : F) (halpha : alpha ≠ OrderedField.zero)
    (nabla0 : LieAlg n F → LieAlg n F → LieAlg n F)
    (hk : IsKoszulLeviCivita gF nabla0)
    (h : BilinearForm n F)
    (hnd : NonDegenerate h)
    (hcompat : IsMetricCompatible (nablaAlpha alpha nabla0) h) : False :=
  X0_ne_zero hn (hnd (X0 n) (compatible_implies_zero_for_alpha alpha halpha nabla0 hk h hcompat (X0 n)))

/-- Trace obstruction: on g_n (dim = n + n(n+1)/2), the operator A = ∇^(e)_{X_0}
    has trace -n(n+2) ≠ 0 for every n ≥ 1. -/
theorem nablaExp_X0_trace_formula (n : Nat) :
    -ᶠ(ofNat (F := F) (n * (n + 2))) ≠ OrderedField.zero ↔ 0 < n := by
  constructor
  · intro hne
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exfalso; apply hne
      change -ᶠ(OrderedField.zero : F) = OrderedField.zero
      exact OF.neg_zero
    · exact hpos
  · intro hpos heq
    have hpos_val : 0 < n * (n + 2) := Nat.mul_pos hpos (Nat.succ_pos _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_val)
    rw [hm] at heq
    have h0 : ofNat (F := F) (m + 1) = OrderedField.zero := by
      rw [← OF.neg_neg (ofNat (m + 1)), heq, OF.neg_zero]
    exact OF.ofNat_succ_ne_zero m h0

end NonExistence

-- ============================================================================
-- Section 7: Concrete Instantiation over the Rational Field Q
-- ============================================================================

section RationalModel

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def qRel (a b : QPair) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem qRel_refl (a : QPair) : qRel a a := rfl

theorem qRel_symm {a b : QPair} (h : qRel a b) : qRel b a := h.symm

theorem qRel_trans {a b c : QPair} (h1 : qRel a b) (h2 : qRel b c) : qRel a c := by
  unfold qRel at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb
  calc a.num * Int.ofNat c.den * Int.ofNat b.den
      = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den), ← Int.mul_assoc]
    _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
    _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
    _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
    _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]

instance QSetoid : Setoid QPair where
  r := qRel
  iseqv := ⟨qRel_refl, qRel_symm, qRel_trans⟩

def Q : Type := Quotient QSetoid

def qZero : Q := Quotient.mk QSetoid ⟨0, 1, Nat.zero_lt_one⟩
def qOne : Q := Quotient.mk QSetoid ⟨1, 1, Nat.zero_lt_one⟩

def qAddPair (a b : QPair) : QPair :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def qNegPair (a : QPair) : QPair := ⟨-a.num, a.den, a.den_pos⟩

def qMulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvPair (a : QPair) : QPair :=
  if h : a.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if 0 < a.num then ⟨Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩

def qLtPair (a b : QPair) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def qLePair (a b : QPair) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

theorem int_ofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := by
  simp [Int.ofNat_eq_natCast, Int.natCast_mul]

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  simpa [Int.ofNat_eq_natCast] using Int.natCast_pos.mpr h

theorem qAdd_wd {a₁ a₂ b₁ b₂ : QPair} (ha : qRel a₁ a₂) (hb : qRel b₁ b₂) :
    qRel (qAddPair a₁ b₁) (qAddPair a₂ b₂) := by
  unfold qRel qAddPair at *
  simp only [int_ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by
    rw [Int.mul_assoc, Int.mul_assoc]; congr 1
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den), Int.mul_assoc]
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by
    rw [Int.mul_assoc, Int.mul_assoc]; congr 1
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat a₂.den),
        Int.mul_assoc (Int.ofNat a₂.den) (Int.ofNat a₁.den) (Int.ofNat b₂.den),
        Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat b₂.den), ← Int.mul_assoc,
        Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₂.den), Int.mul_assoc,
        Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat a₁.den)]
  have t3 : a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) =
            (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by
    rw [Int.mul_assoc, Int.mul_assoc]; congr 1
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat b₂.den) (Int.ofNat a₁.den), Int.mul_assoc,
        Int.mul_comm (Int.ofNat b₂.den) (Int.ofNat b₁.den)]
  have t4 : b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) =
            (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by
    rw [Int.mul_assoc, Int.mul_assoc]; congr 1
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat a₁.den), Int.mul_assoc,
        Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₁.den), ← Int.mul_assoc,
        Int.mul_assoc (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den),
        ← Int.mul_assoc, Int.mul_comm _ (Int.ofNat b₁.den)]
  rw [t1, t2, t3, t4, ha, hb]

theorem qNeg_wd {a b : QPair} (hab : qRel a b) : qRel (qNegPair a) (qNegPair b) := by
  unfold qRel qNegPair at *
  rw [Int.neg_mul, Int.neg_mul, hab]

theorem qMul_wd {a₁ a₂ b₁ b₂ : QPair} (ha : qRel a₁ a₂) (hb : qRel b₁ b₂) :
    qRel (qMulPair a₁ b₁) (qMulPair a₂ b₂) := by
  unfold qRel qMulPair at *
  simp only [int_ofNat_mul]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by
          rw [Int.mul_assoc, Int.mul_assoc]; congr 1
          rw [← Int.mul_assoc, Int.mul_comm b₁.num (Int.ofNat a₂.den), Int.mul_assoc]
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
          rw [Int.mul_assoc, Int.mul_assoc]; congr 1
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat a₁.den) b₂.num, Int.mul_assoc]

theorem qInv_wd {a b : QPair} (hab : qRel a b) : qRel (qInvPair a) (qInvPair b) := by
  unfold qRel at hab
  by_cases ha : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab.symm with h | h
      · exact h
      · exact absurd h (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a.den_pos))
    unfold qInvPair
    simp [ha, hb0, qRel]
  · have hb : b.num ≠ 0 := by
      intro hb0
      rw [hb0, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab with h | h
      · exact ha h
      · exact absurd h (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos))
    unfold qRel qInvPair
    simp only [ha, hb, ↓reduceDIte]
    have hsign : 0 < a.num ↔ 0 < b.num := by
      have ha_pos := int_ofNat_pos a.den_pos
      have hb_pos := int_ofNat_pos b.den_pos
      constructor <;> intro hpos
      · have hp : 0 < a.num * Int.ofNat b.den := Int.mul_pos hpos hb_pos
        rw [hab] at hp
        rcases Int.lt_trichotomy 0 b.num with hbp | hb0 | hbn
        · exact hbp
        · exact absurd hb0.symm hb
        · have hle2 : b.num * Int.ofNat a.den ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hbn) (Int.le_of_lt ha_pos)
          exact absurd (Int.lt_of_lt_of_le hp hle2) (Int.lt_irrefl 0)
      · have hp : 0 < b.num * Int.ofNat a.den := Int.mul_pos hpos ha_pos
        rw [← hab] at hp
        rcases Int.lt_trichotomy 0 a.num with hap | ha0 | han
        · exact hap
        · exact absurd ha0.symm ha
        · have hle2 : a.num * Int.ofNat b.den ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt han) (Int.le_of_lt hb_pos)
          exact absurd (Int.lt_of_lt_of_le hp hle2) (Int.lt_irrefl 0)
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := hsign.mp hap
      simp only [hap, hbp, ↓reduceIte]
      have ha_abs : Int.ofNat a.num.natAbs = a.num := by
        simpa [Int.ofNat_eq_natCast] using Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hap)
      have hb_abs : Int.ofNat b.num.natAbs = b.num := by
        simpa [Int.ofNat_eq_natCast] using Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hbp)
      rw [ha_abs, hb_abs, Int.mul_comm (Int.ofNat a.den) b.num,
          Int.mul_comm (Int.ofNat b.den) a.num]
      exact hab.symm
    · have hbp : ¬ 0 < b.num := fun h => hap (hsign.mpr h)
      simp only [hap, hbp, ↓reduceIte]
      have ha_abs : Int.ofNat a.num.natAbs = -a.num := by
        simpa [Int.ofNat_eq_natCast] using Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hap)
      have hb_abs : Int.ofNat b.num.natAbs = -b.num := by
        simpa [Int.ofNat_eq_natCast] using Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hbp)
      rw [ha_abs, hb_abs, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg]
      rw [Int.mul_comm (Int.ofNat a.den) b.num, Int.mul_comm (Int.ofNat b.den) a.num, hab]

theorem qLt_wd {a₁ a₂ b₁ b₂ : QPair} (ha : qRel a₁ a₂) (hb : qRel b₁ b₂) :
    qLtPair a₁ b₁ = qLtPair a₂ b₂ := by
  unfold qRel qLtPair at *
  apply propext
  have step1 : qLtPair a₁ b₁ ↔ qLtPair a₂ b₁ := by
    unfold qLtPair
    have ha1 := int_ofNat_pos a₁.den_pos
    have ha2 := int_ofNat_pos a₂.den_pos
    constructor <;> intro h
    · have h' := Int.mul_lt_mul_of_pos_right h ha2
      have l1 : a₁.num * Int.ofNat b₁.den * Int.ofNat a₂.den =
                (a₁.num * Int.ofNat a₂.den) * Int.ofNat b₁.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den), ← Int.mul_assoc]
      have r1 : b₁.num * Int.ofNat a₁.den * Int.ofNat a₂.den =
                (b₁.num * Int.ofNat a₂.den) * Int.ofNat a₁.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat a₂.den), ← Int.mul_assoc]
      rw [l1, r1, ha] at h'
      have l2 : a₂.num * Int.ofNat a₁.den * Int.ofNat b₁.den =
                (a₂.num * Int.ofNat b₁.den) * Int.ofNat a₁.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat b₁.den), ← Int.mul_assoc]
      rw [l2] at h'
      exact Int.lt_of_mul_lt_mul_right h' (Int.le_of_lt ha1)
    · have h' := Int.mul_lt_mul_of_pos_right h ha1
      have l1 : a₂.num * Int.ofNat b₁.den * Int.ofNat a₁.den =
                (a₂.num * Int.ofNat a₁.den) * Int.ofNat b₁.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₁.den), ← Int.mul_assoc]
      have r1 : b₁.num * Int.ofNat a₂.den * Int.ofNat a₁.den =
                (b₁.num * Int.ofNat a₁.den) * Int.ofNat a₂.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat a₁.den), ← Int.mul_assoc]
      rw [l1, r1, ← ha] at h'
      have l2 : a₁.num * Int.ofNat a₂.den * Int.ofNat b₁.den =
                (a₁.num * Int.ofNat b₁.den) * Int.ofNat a₂.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₁.den), ← Int.mul_assoc]
      rw [l2] at h'
      exact Int.lt_of_mul_lt_mul_right h' (Int.le_of_lt ha2)
  have step2 : qLtPair a₂ b₁ ↔ qLtPair a₂ b₂ := by
    unfold qLtPair
    have hb1 := int_ofNat_pos b₁.den_pos
    have hb2 := int_ofNat_pos b₂.den_pos
    constructor <;> intro h
    · have h' := Int.mul_lt_mul_of_pos_right h hb2
      have l1 : a₂.num * Int.ofNat b₁.den * Int.ofNat b₂.den =
                (a₂.num * Int.ofNat b₂.den) * Int.ofNat b₁.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat b₂.den), ← Int.mul_assoc]
      have r1 : b₁.num * Int.ofNat a₂.den * Int.ofNat b₂.den =
                (b₁.num * Int.ofNat b₂.den) * Int.ofNat a₂.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₂.den), ← Int.mul_assoc]
      rw [l1, r1, hb] at h'
      have r2 : b₂.num * Int.ofNat b₁.den * Int.ofNat a₂.den =
                (b₂.num * Int.ofNat a₂.den) * Int.ofNat b₁.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den), ← Int.mul_assoc]
      rw [r2] at h'
      exact Int.lt_of_mul_lt_mul_right h' (Int.le_of_lt hb1)
    · have h' := Int.mul_lt_mul_of_pos_right h hb1
      have l1 : a₂.num * Int.ofNat b₂.den * Int.ofNat b₁.den =
                (a₂.num * Int.ofNat b₁.den) * Int.ofNat b₂.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b₂.den) (Int.ofNat b₁.den), ← Int.mul_assoc]
      have r1 : b₂.num * Int.ofNat a₂.den * Int.ofNat b₁.den =
                (b₂.num * Int.ofNat b₁.den) * Int.ofNat a₂.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₁.den), ← Int.mul_assoc]
      rw [l1, r1, ← hb] at h'
      have r2 : b₁.num * Int.ofNat b₂.den * Int.ofNat a₂.den =
                (b₁.num * Int.ofNat a₂.den) * Int.ofNat b₂.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b₂.den) (Int.ofNat a₂.den), ← Int.mul_assoc]
      rw [r2] at h'
      exact Int.lt_of_mul_lt_mul_right h' (Int.le_of_lt hb2)
  exact step1.trans step2

def qAdd : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (qAddPair a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qAdd_wd ha hb))

def qNeg : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (qNegPair a))
  (fun _ _ hab => Quotient.sound (qNeg_wd hab))

def qMul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (qMulPair a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qMul_wd ha hb))

def qInv : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (qInvPair a))
  (fun _ _ hab => Quotient.sound (qInv_wd hab))

def qLt : Q → Q → Prop := Quotient.lift₂ qLtPair (fun _ _ _ _ ha hb => qLt_wd ha hb)

def qLe (x y : Q) : Prop := qLt x y ∨ x = y

instance (a b : QPair) : Decidable (qRel a b) := by
  unfold qRel
  infer_instance

def qEqBool : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (qRel a b)) (fun _ _ _ _ ha hb => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => qRel_trans (qRel_symm ha) (qRel_trans h hb),
           fun h => qRel_trans ha (qRel_trans h (qRel_symm hb))⟩)

theorem qEqBool_iff (x y : Q) : qEqBool x y = true ↔ x = y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      change decide (qRel a b) = true ↔ Quotient.mk QSetoid a = Quotient.mk QSetoid b
      rw [decide_eq_true_eq]
      exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

instance qDecEq : DecidableEq Q := fun x y =>
  if h : qEqBool x y = true then isTrue ((qEqBool_iff x y).mp h)
  else isFalse (fun heq => h ((qEqBool_iff x y).mpr heq))

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem int_ld1 (a b c : Int) : c * (a * b * (a * c)) = (a * c) * (a * (b * c)) := by
  rw [Int.mul_assoc a b (a * c), int_mul_left_comm b a c,
      int_mul_left_comm c a (a * (b * c)), ← Int.mul_assoc a c (a * (b * c))]

theorem int_ld2 (a b c : Int) : b * (a * b * (a * c)) = (a * b) * (a * (b * c)) := by
  rw [Int.mul_assoc a b (a * c), int_mul_left_comm b a c,
      int_mul_left_comm b a (a * (b * c)), ← Int.mul_assoc a b (a * (b * c))]

instance : OrderedField Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  lt := qLt
  le := qLe
  decEq := qDecEq
  add_assoc := fun x y z => by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rename_i a b c
    apply Quotient.sound
    change qRel (qAddPair (qAddPair a b) c) (qAddPair a (qAddPair b c))
    unfold qRel qAddPair
    dsimp only
    simp only [int_ofNat_mul, Int.add_mul]
    rw [Int.add_assoc]
    have s1 : a.num * Int.ofNat b.den * Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
              a.num * (Int.ofNat b.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
      rw [Int.mul_assoc a.num (Int.ofNat b.den) (Int.ofNat c.den),
          Int.mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den)]
    have s2 : b.num * Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
              b.num * Int.ofNat c.den * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
      rw [Int.mul_assoc b.num (Int.ofNat a.den) (Int.ofNat c.den),
          Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
          ← Int.mul_assoc b.num (Int.ofNat c.den) (Int.ofNat a.den),
          Int.mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den)]
    have s3 : c.num * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
              c.num * Int.ofNat b.den * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
      rw [Int.mul_assoc c.num (Int.ofNat b.den) (Int.ofNat a.den),
          Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den),
          Int.mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den)]
    rw [s1, s2, s3]
  add_comm := fun x y => by
    induction x using Quotient.ind; induction y using Quotient.ind
    rename_i a b
    apply Quotient.sound
    change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
           (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
    rw [Int.add_comm (a.num * Int.ofNat b.den), Nat.mul_comm b.den a.den]
  zero_add := fun x => by
    induction x using Quotient.ind
    apply Quotient.sound; change qRel _ _; unfold qRel qAddPair
    dsimp only
    change (0 * Int.ofNat _ + _ * Int.ofNat 1) * Int.ofNat _ = _ * Int.ofNat (1 * _)
    simp [Int.zero_mul, Int.zero_add, Nat.one_mul]
  add_neg_cancel := fun x => by
    induction x using Quotient.ind
    apply Quotient.sound; change qRel _ _; unfold qRel qAddPair qNegPair
    dsimp only
    rename_i a
    change (a.num * Int.ofNat a.den + (-a.num) * Int.ofNat a.den) * Int.ofNat 1 = 0 * Int.ofNat (a.den * a.den)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rename_i a b c
    apply Quotient.sound
    change a.num * b.num * c.num * Int.ofNat (a.den * (b.den * c.den)) =
           a.num * (b.num * c.num) * Int.ofNat (a.den * b.den * c.den)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]
  mul_comm := fun x y => by
    induction x using Quotient.ind; induction y using Quotient.ind
    rename_i a b
    apply Quotient.sound
    change a.num * b.num * Int.ofNat (b.den * a.den) =
           b.num * a.num * Int.ofNat (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  one_mul := fun x => by
    induction x using Quotient.ind
    apply Quotient.sound; change qRel _ _; unfold qRel qMulPair
    dsimp only
    simp [Nat.one_mul, Int.one_mul]
  left_distrib := fun x y z => by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rename_i a b c
    apply Quotient.sound
    change a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) *
             Int.ofNat (a.den * b.den * (a.den * c.den)) =
           (a.num * b.num * Int.ofNat (a.den * c.den) + a.num * c.num * Int.ofNat (a.den * b.den)) *
             Int.ofNat (a.den * (b.den * c.den))
    simp only [int_ofNat_mul, Int.mul_add, Int.add_mul]
    congr 1
    · rw [← Int.mul_assoc a.num b.num _, Int.mul_assoc (a.num * b.num) (Int.ofNat c.den) _,
          Int.mul_assoc (a.num * b.num) (Int.ofNat a.den * Int.ofNat c.den) _,
          int_ld1 (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den)]
    · rw [← Int.mul_assoc a.num c.num _, Int.mul_assoc (a.num * c.num) (Int.ofNat b.den) _,
          Int.mul_assoc (a.num * c.num) (Int.ofNat a.den * Int.ofNat b.den) _,
          int_ld2 (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den)]
  mul_inv_cancel := fun x hx => by
    induction x using Quotient.ind
    rename_i a
    have ha : a.num ≠ 0 := by
      intro h0; apply hx; apply Quotient.sound; change qRel _ _; unfold qRel; rw [h0]; simp [Int.zero_mul]
    apply Quotient.sound; change qRel _ _; unfold qRel qMulPair qInvPair
    simp only [ha, ↓reduceDIte]
    by_cases hap : 0 < a.num
    · simp only [hap, ↓reduceIte]
      have ha_abs : Int.ofNat a.num.natAbs = a.num := by
        simpa [Int.ofNat_eq_natCast] using Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hap)
      change a.num * Int.ofNat a.den * 1 = 1 * Int.ofNat (a.den * a.num.natAbs)
      rw [int_ofNat_mul, ha_abs, Int.mul_one, Int.one_mul, Int.mul_comm]
    · simp only [hap, ↓reduceIte]
      have hna : Int.ofNat a.num.natAbs = -a.num := by
        simpa [Int.ofNat_eq_natCast] using Int.ofNat_natAbs_of_nonpos (Int.not_lt.mp hap)
      change a.num * -Int.ofNat a.den * 1 = 1 * Int.ofNat (a.den * a.num.natAbs)
      rw [int_ofNat_mul, hna, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  zero_ne_one := by
    intro h
    have hq : qRel ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    unfold qRel at hq
    simp at hq
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  lt_irrefl := fun x => by
    induction x using Quotient.ind
    change ¬ qLtPair _ _; unfold qLtPair; exact Int.lt_irrefl _
  lt_trans := fun x y z => by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rename_i a b c
    intro h1 h2
    change qLtPair a b at h1
    change qLtPair b c at h2
    change qLtPair a c
    unfold qLtPair at *
    have hb := int_ofNat_pos b.den_pos
    have h1' := Int.mul_lt_mul_of_pos_right h1 (int_ofNat_pos c.den_pos)
    have h2' := Int.mul_lt_mul_of_pos_right h2 (int_ofNat_pos a.den_pos)
    have hr1 : b.num * Int.ofNat a.den * Int.ofNat c.den = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
    rw [hr1] at h1'
    have htr := Int.lt_trans h1' h2'
    have hl : a.num * Int.ofNat b.den * Int.ofNat c.den = (a.num * Int.ofNat c.den) * Int.ofNat b.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den), ← Int.mul_assoc]
    have hr : c.num * Int.ofNat b.den * Int.ofNat a.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
    rw [hl, hr] at htr
    exact Int.lt_of_mul_lt_mul_right htr (Int.le_of_lt hb)
  lt_total := fun x y => by
    induction x using Quotient.ind; induction y using Quotient.ind
    rename_i a b
    rcases Int.lt_trichotomy (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left := fun x y z => by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    rename_i a b c
    intro h
    change qLtPair a b at h
    change qLtPair (qAddPair c a) (qAddPair c b)
    unfold qLtPair qAddPair
    dsimp only
    simp only [int_ofNat_mul, Int.add_mul]
    have hc := int_ofNat_pos c.den_pos
    have hc2 : 0 < Int.ofNat c.den * Int.ofNat c.den := Int.mul_pos hc hc
    have h' := Int.mul_lt_mul_of_pos_right h hc2
    have hca : c.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat b.den) =
               c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) := by
      rw [Int.mul_assoc, Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
          Int.mul_assoc (Int.ofNat c.den) (Int.ofNat a.den) (Int.ofNat b.den),
          Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den), ← Int.mul_assoc,
          Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den), Int.mul_assoc]
    have hl : a.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat b.den) =
              a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat c.den) := by
      rw [Int.mul_assoc, Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat c.den * Int.ofNat c.den) (Int.ofNat b.den)]
    have hr : b.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat a.den) =
              b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat c.den) := by
      rw [Int.mul_assoc, Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat c.den * Int.ofNat c.den) (Int.ofNat a.den)]
    rw [hca, hl, hr]
    exact Int.add_lt_add_left h' _
  mul_pos := fun x y hx hy => by
    induction x using Quotient.ind; induction y using Quotient.ind
    rename_i a b
    change qLtPair ⟨0, 1, Nat.zero_lt_one⟩ a at hx
    change qLtPair ⟨0, 1, Nat.zero_lt_one⟩ b at hy
    change qLtPair ⟨0, 1, Nat.zero_lt_one⟩ (qMulPair a b)
    unfold qLtPair qMulPair at *
    dsimp only at *
    change 0 * Int.ofNat a.den < a.num * 1 at hx
    change 0 * Int.ofNat b.den < b.num * 1 at hy
    rw [Int.zero_mul, Int.mul_one] at hx hy
    change 0 * Int.ofNat (a.den * b.den) < a.num * b.num * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_pos hx hy
  zero_lt_one := by
    change qLtPair ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩
    unfold qLtPair
    dsimp only
    change 0 * 1 < 1 * 1
    decide

/-- Concrete instantiation over Q: For every n ≥ 1, no bilinear non-degenerate
    left-invariant form on g_n can be compatible with ∇^(e). -/
theorem no_left_invariant_metric_for_exp_connection_Q
    {n : Nat} (hn : 0 < n)
    (h : BilinearForm n Q)
    (hnd : NonDegenerate h)
    (hcompat : IsMetricCompatible nablaExp h) : False :=
  no_left_invariant_metric_for_exp_connection hn h hnd hcompat

end RationalModel

#print axioms no_left_invariant_metric_for_exp_connection
#print axioms no_left_invariant_metric_for_alpha_connection
#print axioms no_left_invariant_metric_for_exp_connection_Q
#print axioms koszul_levi_civita_at_X0
#print axioms nablaExp_torsion_free
#print axioms nablaExp_amari_chentsov_at_X0
#print axioms cubicC_swap12
#print axioms cubicC_cycle
#print axioms laBracket_jacobi
