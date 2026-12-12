-- trureturing-ref: 79862bf46c550deb12b0e2558342eb02c1d3c0b3
import Target
import D5.S3.Factorization.A380056

open Finset

private theorem Hanna.filter (r : ℕ) (hr : 0 < r) :
    (∑ j ∈ range (2 * r + 1),
      if j % 4 = (2 * r + 2) % 4 then ((2 * r).choose j : ZMod 5) else 0) = 1 := by
  have binom (x : ZMod 5) :
      (∑ j ∈ range (2 * r + 1), x ^ j * ((2 * r).choose j : ZMod 5)) =
        (x + 1) ^ (2 * r) := by
    simpa only [one_pow, mul_one] using (add_pow x 1 (2 * r)).symm
  have indicator (j : ℕ) :
      (if j % 4 = (2 * r + 2) % 4 then (1 : ZMod 5) else 0) =
        4 * (1 ^ j + (-1) ^ j + (-1) ^ (r + 1) * (2 ^ j + 3 ^ j)) := by
    have key : (2 * r + 2) % 4 = (2 * (r % 2) + 2) % 4 := by omega
    rw [key, one_pow, pow_succ, pow_eq_pow_mod r (by decide : (-1 : ZMod 5) ^ 2 = 1),
      pow_eq_pow_mod j (by decide : (-1 : ZMod 5) ^ 4 = 1),
      pow_eq_pow_mod j (by decide : (2 : ZMod 5) ^ 4 = 1),
      pow_eq_pow_mod j (by decide : (3 : ZMod 5) ^ 4 = 1)]
    have hj := Nat.mod_lt j (by decide : 0 < 4)
    have hr' := Nat.mod_lt r (by decide : 0 < 2)
    interval_cases r % 2 <;> interval_cases j % 4 <;> decide
  calc
    _ = ∑ j ∈ range (2 * r + 1),
        4 * (1 ^ j + (-1) ^ j + (-1) ^ (r + 1) * (2 ^ j + 3 ^ j)) *
          ((2 * r).choose j : ZMod 5) := by
      apply sum_congr rfl
      intro j _
      rw [← indicator]
      split_ifs <;> simp
    _ = 4 * ((1 + 1) ^ (2 * r) + (-1 + 1) ^ (2 * r) +
        (-1) ^ (r + 1) * ((2 + 1) ^ (2 * r) + (3 + 1) ^ (2 * r))) := by
      simp only [mul_assoc, add_mul, ← mul_sum, sum_add_distrib, binom]
    _ = 1 := by
      simp only [pow_mul, show (1 + 1 : ZMod 5) ^ 2 = -1 by decide,
        show (-1 + 1 : ZMod 5) ^ 2 = 0 by decide, zero_pow hr.ne',
        show (2 + 1 : ZMod 5) ^ 2 = -1 by decide,
        show (3 + 1 : ZMod 5) ^ 2 = 1 by decide, one_pow, add_zero]
      rw [pow_eq_pow_mod r (by decide : (-1 : ZMod 5) ^ 2 = 1),
        pow_succ]
      have hm := Nat.mod_lt r (by decide : 0 < 2)
      rw [pow_eq_pow_mod r (by decide : (-1 : ZMod 5) ^ 2 = 1)]
      interval_cases r % 2 <;> decide

private def Hanna.residue (n : ℕ) : ZMod 5 :=
  if n = 0 ∨ n % 2 = 1 then 1 else 0

private theorem Hanna.residue_recurrence (r : ℕ) (hr : 0 < r) :
    ∑ j ∈ range (r + 1),
      (-1 : ZMod 5) ^ j * ((2 * r).choose (2 * j) : ZMod 5) * Hanna.residue (r - j) = 0 := by
  have filtered :
      (∑ j ∈ range (r + 1),
        if (r - j) % 2 = 1 then ((2 * r).choose (2 * j) : ZMod 5) else 0) = 1 := by
    rw [← Hanna.filter r hr]
    simp only [← sum_filter]
    apply sum_bij (fun j _ => 2 * j)
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro j _ k _ h
      omega
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      refine ⟨k / 2, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        omega
      · omega
    · intro j _
      rfl
  have term (j : ℕ) (hj : j ∈ range (r + 1)) :
      (-1 : ZMod 5) ^ j * ((2 * r).choose (2 * j) : ZMod 5) * Hanna.residue (r - j) =
        (if j = r then (-1) ^ r else 0) -
        (-1) ^ r * (if (r - j) % 2 = 1 then ((2 * r).choose (2 * j) : ZMod 5) else 0) := by
    have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases heq : j = r
    · subst j
      simp [Hanna.residue]
    · have hsub : r - j ≠ 0 := by omega
      by_cases hodd : (r - j) % 2 = 1
      · have hsign : (-1 : ZMod 5) ^ j = -((-1) ^ r) := by
          rw [pow_eq_pow_mod j (by decide : (-1 : ZMod 5) ^ 2 = 1),
            pow_eq_pow_mod r (by decide : (-1 : ZMod 5) ^ 2 = 1)]
          have hj' := Nat.mod_lt j (by decide : 0 < 2)
          have hr' := Nat.mod_lt r (by decide : 0 < 2)
          have hpar : j % 2 ≠ r % 2 := by omega
          interval_cases j % 2 <;> interval_cases r % 2 <;> first | contradiction | decide
        simp [Hanna.residue, heq, hodd, hsign]
      · simp [Hanna.residue, heq, hsub, hodd]
  rw [sum_congr rfl term, sum_sub_distrib, ← mul_sum, filtered]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro a E hzero hrec hformula
  have residues (r : ℕ) : (E r : ZMod 5) = Hanna.residue r := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [hzero, Hanna.residue]
      have recurrence := congrArg (Int.castRingHom (ZMod 5)) (hrec r hr)
      simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero,
        Int.coe_castRingHom, Int.cast_natCast] at recurrence
      have candidate := Hanna.residue_recurrence r hr
      rw [sum_range_succ'] at recurrence candidate
      simp only [pow_zero, one_mul, Nat.mul_zero, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero] at recurrence candidate
      have tail :
          (∑ j ∈ range r, (-1 : ZMod 5) ^ (j + 1) *
            ((2 * r).choose (2 * (j + 1)) : ZMod 5) * (E (r - (j + 1)) : ZMod 5)) =
          ∑ j ∈ range r, (-1 : ZMod 5) ^ (j + 1) *
            ((2 * r).choose (2 * (j + 1)) : ZMod 5) * Hanna.residue (r - (j + 1)) := by
        apply sum_congr rfl
        intro j hj
        have hjr := mem_range.mp hj
        rw [ih _ (by omega)]
      rw [tail] at recurrence
      exact add_left_cancel (recurrence.trans candidate.symm)
  apply D5.S3.Factorization.A380056.a380056_div_five a E hformula hzero
  intro r hr
  have h := congrArg ZMod.val (residues r)
  rw [ZMod.val_natCast] at h
  by_cases ho : r % 2 = 1 <;> simpa [Hanna.residue, hr.ne', ho, show (1 : ZMod 5).val = 1 by decide] using h
