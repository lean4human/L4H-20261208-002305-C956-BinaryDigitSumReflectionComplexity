import Target

open ReflectionComplexity

private def digitSum (i : ℕ) := (Nat.digits 2 i).sum

private theorem digitSum_even (k : ℕ) : digitSum (2 * k) = digitSum k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rfl
  unfold digitSum
  rw [show 2 * k = 0 + 2 * k by omega,
    Nat.digits_add 2 (by decide) 0 k (by decide) (Or.inr hk)]
  simp

private theorem digitSum_odd (k : ℕ) : digitSum (2 * k + 1) = digitSum k + 1 := by
  unfold digitSum
  rw [show 2 * k + 1 = 1 + 2 * k by omega,
    Nat.digits_add 2 (by decide) 1 k (by decide) (Or.inl (by decide))]
  simp [Nat.add_comm]

-- Cyclic successor in the alphabet of residues modulo m.
private def next {m : ℕ} (a b : Fin m) : Prop :=
  b.val = a.val + 1 ∨ (a.val + 1 = m ∧ b.val = 0)

private theorem next_ne {m : ℕ} (hm : 4 < m) {a b : Fin m} (h : next a b) : a ≠ b := by
  intro hab
  subst b
  rcases h with h | ⟨h₁, h₂⟩ <;> omega

private theorem next_asymm {m : ℕ} (hm : 4 < m) {a b : Fin m}
    (hab : next a b) (hba : next b a) : False := by
  rcases hab with h | ⟨h₁, h₂⟩ <;> rcases hba with h' | ⟨h₁', h₂'⟩ <;>
    omega

private theorem next_inj_left {m : ℕ} {a b c : Fin m}
    (hac : next a c) (hbc : next b c) : a = b := by
  apply Fin.ext
  rcases hac with h | ⟨h₁, h₂⟩ <;> rcases hbc with h' | ⟨h₁', h₂'⟩ <;>
    omega

private theorem next_inj_right {m : ℕ} {a b c : Fin m}
    (hab : next a b) (hac : next a c) : b = c := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rcases hab with h | ⟨h₁, h₂⟩ <;> rcases hac with h' | ⟨h₁', h₂'⟩ <;>
    omega

private theorem even_step (m : ℕ) (hm : 4 < m) (k : ℕ) :
    next (binaryDigitSumWord m (by omega) (2 * k))
      (binaryDigitSumWord m (by omega) (2 * k + 1)) := by
  change next (⟨digitSum (2 * k) % m, _⟩ : Fin m) ⟨digitSum (2 * k + 1) % m, _⟩
  unfold next
  dsimp only
  rw [digitSum_even, digitSum_odd, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hlt := Nat.mod_lt (digitSum k) (by omega : 0 < m)
  by_cases h : digitSum k % m + 1 < m
  · left
    exact Nat.mod_eq_of_lt h
  · right
    have heq : digitSum k % m + 1 = m := by omega
    exact ⟨heq, by rw [heq, Nat.mod_self]⟩

private theorem equal_step (m : ℕ) (hm : 4 < m) (k : ℕ) :
    binaryDigitSumWord m (by omega) (4 * k + 1) =
      binaryDigitSumWord m (by omega) (4 * k + 2) := by
  apply Fin.ext
  change digitSum (4 * k + 1) % m = digitSum (4 * k + 2) % m
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega,
    show 4 * k + 2 = 2 * (2 * k + 1) by omega,
    digitSum_odd, digitSum_even, digitSum_even, digitSum_odd]

private theorem step_at_even (m : ℕ) (hm : 4 < m) (i : ℕ) (hi : i % 2 = 0) :
    next (binaryDigitSumWord m (by omega) i) (binaryDigitSumWord m (by omega) (i + 1)) := by
  convert even_step m hm (i / 2) using 1 <;> congr 1 <;> omega

private theorem triple_step (m : ℕ) (hm : 4 < m) (i : ℕ) :
    let t := binaryDigitSumWord m (by omega)
    next (t i) (t (i + 1)) ∨ next (t (i + 1)) (t (i + 2)) := by
  dsimp
  by_cases hi : i % 2 = 0
  · exact Or.inl (step_at_even m hm i hi)
  · right
    exact step_at_even m hm (i + 1) (by omega)

-- Two reverse occurrences of a length-three factor must be palindromic.
private theorem triple_palindrome (m : ℕ) (hm : 4 < m) (i j : ℕ)
    (h₀ : binaryDigitSumWord m (by omega) i = binaryDigitSumWord m (by omega) (j + 2))
    (h₁ : binaryDigitSumWord m (by omega) (i + 1) = binaryDigitSumWord m (by omega) (j + 1))
    (h₂ : binaryDigitSumWord m (by omega) (i + 2) = binaryDigitSumWord m (by omega) j) :
    binaryDigitSumWord m (by omega) i = binaryDigitSumWord m (by omega) (i + 2) := by
  have hl := triple_step m hm i
  have hr := triple_step m hm j
  dsimp only at hl hr
  rw [← h₂, ← h₁, ← h₀] at hr
  rcases hl with h | h <;> rcases hr with h' | h'
  · exact next_inj_left h h'
  · exact (next_asymm hm h h').elim
  · exact (next_asymm hm h h').elim
  · exact next_inj_right h' h

private theorem palindrome_ne (m : ℕ) (hm : 4 < m) (i : ℕ)
    (h : binaryDigitSumWord m (by omega) i = binaryDigitSumWord m (by omega) (i + 2)) :
    binaryDigitSumWord m (by omega) i ≠ binaryDigitSumWord m (by omega) (i + 1) := by
  rcases triple_step m hm i with hs | hs
  · exact next_ne hm hs
  · intro he
    exact next_ne hm hs (he.symm.trans h)

private theorem four_start_even (m : ℕ) (hm : 4 < m) (i : ℕ)
    (h₀ : binaryDigitSumWord m (by omega) i ≠ binaryDigitSumWord m (by omega) (i + 1))
    (h₂ : binaryDigitSumWord m (by omega) (i + 2) ≠ binaryDigitSumWord m (by omega) (i + 3)) :
    i % 2 = 0 := by
  by_contra hi
  have hmod : i % 4 = 1 ∨ (i + 2) % 4 = 1 := by omega
  rcases hmod with h | h
  · apply h₀
    convert equal_step m hm (i / 4) using 1 <;> congr 1 <;> omega
  · apply h₂
    convert equal_step m hm ((i + 2) / 4) using 1 <;> congr 1 <;> omega

-- An alternating four-letter factor cannot occur in both orientations.
private theorem four_not_reverse (m : ℕ) (hm : 4 < m) (i j : ℕ)
    (h₀ : binaryDigitSumWord m (by omega) i = binaryDigitSumWord m (by omega) (j + 3))
    (h₁ : binaryDigitSumWord m (by omega) (i + 1) = binaryDigitSumWord m (by omega) (j + 2))
    (h₂ : binaryDigitSumWord m (by omega) (i + 2) = binaryDigitSumWord m (by omega) (j + 1))
    (h₃ : binaryDigitSumWord m (by omega) (i + 3) = binaryDigitSumWord m (by omega) j) :
    False := by
  have ha := triple_palindrome m hm i (j + 1) (by simpa [Nat.add_assoc] using h₀)
    (by simpa [Nat.add_assoc] using h₁) h₂
  have hb := triple_palindrome m hm (i + 1) j h₁
    (by simpa [Nat.add_assoc] using h₂) (by simpa [Nat.add_assoc] using h₃)
  have hne := palindrome_ne m hm i ha
  have hne' : binaryDigitSumWord m (by omega) (i + 2) ≠
      binaryDigitSumWord m (by omega) (i + 3) := by
    rw [← ha, ← (show binaryDigitSumWord m (by omega) (i + 1) =
      binaryDigitSumWord m (by omega) (i + 3) by simpa [Nat.add_assoc] using hb)]
    exact hne
  have hi := four_start_even m hm i hne hne'
  have hj := four_start_even m hm j
    (by rw [← h₃, ← h₂]; exact Ne.symm hne')
    (by rw [← h₁, ← h₀]; exact Ne.symm hne)
  have hs := step_at_even m hm i hi
  have hs' := step_at_even m hm j hj
  rw [← h₃, ← h₂] at hs'
  rw [← ha, ← (show binaryDigitSumWord m (by omega) (i + 1) =
      binaryDigitSumWord m (by omega) (i + 3) by simpa [Nat.add_assoc] using hb)] at hs'
  exact next_asymm hm hs hs'

private theorem reversed_factors_equal (m : ℕ) (hm : 4 < m) (n : ℕ) (hn : 3 ≤ n)
    (i j : ℕ)
    (h : factor (binaryDigitSumWord m (by omega)) n j =
      reverseWord (factor (binaryDigitSumWord m (by omega)) n i)) :
    factor (binaryDigitSumWord m (by omega)) n j =
      factor (binaryDigitSumWord m (by omega)) n i := by
  have eqAt (k : ℕ) (hk : k < n) :
      binaryDigitSumWord m (by omega) (i + k) =
        binaryDigitSumWord m (by omega) (j + (n - 1 - k)) := by
    have h' := congrFun h (Fin.rev ⟨k, hk⟩)
    rw [show n - 1 - k = n - (k + 1) by omega]
    simpa [factor, reverseWord, Function.comp_apply, Fin.val_rev] using h'.symm
  by_cases h3 : n = 3
  · subst n
    have h₀ := eqAt 0 (by decide)
    have h₁ := eqAt 1 (by decide)
    have h₂ := eqAt 2 (by decide)
    have hpal := triple_palindrome m hm i j (by simpa using h₀)
      (by simpa using h₁) (by simpa using h₂)
    funext k
    fin_cases k
    · simpa [factor] using (show binaryDigitSumWord m (by omega) j =
        binaryDigitSumWord m (by omega) i by simpa using h₂.symm.trans hpal.symm)
    · simpa [factor] using h₁.symm
    · simpa [factor] using (show binaryDigitSumWord m (by omega) (j + 2) =
        binaryDigitSumWord m (by omega) (i + 2) by simpa using h₀.symm.trans hpal)
  · exfalso
    have h₀ := eqAt 0 (by omega)
    have h₁ := eqAt 1 (by omega)
    have h₂ := eqAt 2 (by omega)
    have h₃ := eqAt 3 (by omega)
    exact four_not_reverse m hm i (j + (n - 4))
      (by convert h₀ using 1; congr 1; omega)
      (by convert h₁ using 1; congr 1; omega)
      (by convert h₂ using 1; congr 1; omega)
      (by convert h₃ using 1)

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm n hn
  classical
  let t := binaryDigitSumWord m (by omega)
  change reflectionComplexity t n = factorComplexity t n
  let S := reflectionSetoid t n
  let q : ↥(factors t n) → Quotient S := Quotient.mk S
  have injective : Function.Injective q := by
    intro u v h
    apply Subtype.ext
    have hr : S.r u v := Quotient.exact h
    change v.val = u.val ∨ v.val = reverseWord u.val at hr
    rcases hr with hr | hr
    · exact hr.symm
    · have hu : ∃ i, u.val = factor t n i := (Finset.mem_filter.mp u.property).2
      have hv : ∃ j, v.val = factor t n j := (Finset.mem_filter.mp v.property).2
      obtain ⟨i, hi⟩ := hu
      obtain ⟨j, hj⟩ := hv
      rw [hi, hj] at hr ⊢
      exact (reversed_factors_equal m hm n hn i j hr).symm
  have surjective : Function.Surjective q := Quotient.mk_surjective
  have e := Equiv.ofBijective q ⟨injective, surjective⟩
  change Nat.card (Quotient S) = (factors t n).card
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
