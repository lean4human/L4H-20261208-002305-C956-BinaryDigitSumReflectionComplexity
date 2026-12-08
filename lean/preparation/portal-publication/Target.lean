import Mathlib

/-- The length-`n` contiguous factor beginning at index `i`. -/
def ReflectionComplexity.factor {A : Type*} (x : ℕ → A) (n i : ℕ) : Fin n → A :=
  fun k => x (i + k)

/-- The distinct length-`n` factors occurring in the sequence. -/
noncomputable def ReflectionComplexity.factors {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    Finset (Fin n → A) := by
  classical
  exact Finset.univ.filter fun w => ∃ i, w = ReflectionComplexity.factor x n i

def ReflectionComplexity.reverseWord {A : Type*} {n : ℕ} (w : Fin n → A) : Fin n → A :=
  w ∘ Fin.rev

def ReflectionComplexity.reflectivelyEquivalent {A : Type*} {n : ℕ} (u v : Fin n → A) : Prop :=
  v = u ∨ v = ReflectionComplexity.reverseWord u

/-- Restrict equality up to reversal to the factors that actually occur. -/
def ReflectionComplexity.reflectionSetoid {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) :
    Setoid ↥(ReflectionComplexity.factors x n) where
  r u v := ReflectionComplexity.reflectivelyEquivalent u.val v.val
  iseqv := by
    have reverseReverse (w : Fin n → A) : ReflectionComplexity.reverseWord (ReflectionComplexity.reverseWord w) = w := by
      funext k
      simp [ReflectionComplexity.reverseWord]
    change Equivalence (fun u v : ↥(ReflectionComplexity.factors x n) => v.val = u.val ∨ v.val = ReflectionComplexity.reverseWord u.val)
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro u v h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, reverseReverse])
    · intro u v w huv hvw
      rcases huv with huv | huv <;> rcases hvw with hvw | hvw
      · exact Or.inl (hvw.trans huv)
      · exact Or.inr (by rw [hvw, huv])
      · exact Or.inr (hvw.trans huv)
      · exact Or.inl (by rw [hvw, huv, reverseReverse])

noncomputable def ReflectionComplexity.factorComplexity {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) : ℕ :=
  (ReflectionComplexity.factors x n).card

noncomputable def ReflectionComplexity.reflectionComplexity {A : Type*} [Fintype A] (x : ℕ → A) (n : ℕ) : ℕ :=
  Nat.card (Quotient (ReflectionComplexity.reflectionSetoid x n))

/-- The number of ones in the base-two expansion of `i`, reduced modulo `m`. -/
def ReflectionComplexity.binaryDigitSumWord (m : ℕ) (hm : 0 < m) (i : ℕ) : Fin m :=
  ⟨(Nat.digits 2 i).sum % m, Nat.mod_lt _ hm⟩

/-- The binary digit-sum case suggested after Question 62 in arXiv v4. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (hm : 4 < m) (n : ℕ), 3 ≤ n →
    let t := ReflectionComplexity.binaryDigitSumWord m (Nat.zero_lt_of_lt hm)
    ReflectionComplexity.reflectionComplexity t n =
      ReflectionComplexity.factorComplexity t n
