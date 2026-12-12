import MixedCertificate

namespace MixedCertificate

open scoped BigOperators ComplexConjugate

def phase (i : Fin 4) : GaussianInt := (⟨0, 1⟩ : GaussianInt) ^ i.val

abbrev Basis := Fin 3 → Fin 2
abbrev Mixture := (Fin 4 × Fin 4) ⊕ Basis

def phaseAt (e : Fin 4 × Fin 4) (i : Fin 3) : GaussianInt :=
  phase (if i = 0 then e.1 else if i = 1 then e.2 else -(e.1 + e.2))

def amplitude (e : Fin 4 × Fin 4) (i : Fin 3) (b : Fin 2) : GaussianInt :=
  if b = 0 then 2 else phaseAt e i

-- The first sixteen terms average product projectors with phases whose product is one.
def matrixInt (t : Mixture) (i : Fin 3) (a b : Fin 2) : GaussianInt :=
  match t with
  | .inl e => amplitude e i a * star (amplitude e i b)
  | .inr basis => if a = basis i ∧ b = basis i then 5 else 0

-- The other eight terms fill the residual diagonal with computational basis projectors.
def weightNat : Mixture → ℕ
  | .inl _ => 875
  | .inr b =>
      let zeros := ((Finset.univ : Finset (Fin 3)).filter (fun i => b i = 0)).card
      16 * (8 * marginalNat b b - 7 * 4 ^ zeros)

noncomputable def localState (t : Mixture) (i : Fin 3) (a b : Fin 2) : ℂ :=
  GaussianInt.toComplex (matrixInt t i a b) / 5

noncomputable def weight (t : Mixture) : ℝ := (weightNat t : ℝ) / 537600

theorem local_hermitian_int :
    ∀ (t : Mixture) (i : Fin 3) (a b : Fin 2), matrixInt t i a b = star (matrixInt t i b a) := by
  decide +kernel

theorem local_trace_int :
    ∀ (t : Mixture) (i : Fin 3), (∑ a : Fin 2, matrixInt t i a a) = 5 := by
  decide +kernel

theorem local_hermitian (t : Mixture) (i : Fin 3) (a b : Fin 2) :
    localState t i a b = star (localState t i b a) := by
  unfold localState
  rw [local_hermitian_int t i a b]
  simp

theorem local_trace (t : Mixture) (i : Fin 3) :
    (∑ a : Fin 2, localState t i a a) = 1 := by
  simp only [localState, ← Finset.sum_div, ← map_sum, local_trace_int, map_ofNat]
  norm_num

theorem phase_positive (u v : Fin 2 → ℂ) :
    0 ≤ (∑ a : Fin 2, ∑ b : Fin 2, star (v a) * (u a * star (u b) / 5) * v b).re := by
  let z := ∑ a : Fin 2, star (v a) * u a
  have h : (∑ a : Fin 2, ∑ b : Fin 2, star (v a) * (u a * star (u b) / 5) * v b) =
      (star z * z) / 5 := by
    unfold z
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h, mul_comm (star z) z]
  change 0 ≤ (z * (starRingEnd ℂ) z / 5).re
  rw [Complex.mul_conj]
  simpa [← Complex.ofReal_div] using
    (div_nonneg (Complex.normSq_nonneg z) (by norm_num : (0 : ℝ) ≤ 5))

theorem local_positive (t : Mixture) (i : Fin 3) (v : Fin 2 → ℂ) :
    0 ≤ (∑ a : Fin 2, ∑ b : Fin 2, star (v a) * localState t i a b * v b).re := by
  cases t with
  | inl e =>
    simpa only [localState, matrixInt, map_mul, GaussianInt.toComplex_star] using
      (show 0 ≤ (∑ a : Fin 2, ∑ b : Fin 2, star (v a) *
          (GaussianInt.toComplex (amplitude e i a) *
            (starRingEnd ℂ) (GaussianInt.toComplex (amplitude e i b)) / 5) * v b).re
        from phase_positive (fun b => GaussianInt.toComplex (amplitude e i b)) v)
  | inr basis =>
    have h (a b : Fin 2) :
        localState (.inr basis) i a b = if a = basis i ∧ b = basis i then 1 else 0 := by
      by_cases hc : a = basis i ∧ b = basis i <;> norm_num [localState, matrixInt, hc, map_ofNat]
    simp only [h]
    have ht : (∑ a : Fin 2, ∑ b : Fin 2, star (v a) *
        (if a = basis i ∧ b = basis i then 1 else 0) * v b) =
        star (v (basis i)) * v (basis i) := by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, mul_one]
      simp [ite_and]
    rw [ht, mul_comm]
    change 0 ≤ (v (basis i) * (starRingEnd ℂ) (v (basis i))).re
    rw [Complex.mul_conj]
    simpa using Complex.normSq_nonneg (v (basis i))

theorem weight_sum_nat : (∑ t : Mixture, weightNat t) = 537600 := by
  decide +kernel

theorem weight_sum : (∑ t : Mixture, weight t) = 1 := by
  simp only [weight, ← Finset.sum_div, ← Nat.cast_sum, weight_sum_nat]
  norm_num

def rawMixture (x y : Basis) : GaussianInt :=
  ∑ t : Mixture, (weightNat t : GaussianInt) * (∏ i : Fin 3, matrixInt t i (x i) (y i))

-- Clear all denominators before checking the sixty-four entries in Gaussian integers.
theorem rawMixture_eq (x y : Basis) :
    rawMixture x y = (marginalNat x y : GaussianInt) * 16000 := by
  revert x y
  decide +kernel

theorem mixture_value (x y : Basis) :
    (∑ t : Mixture, (weight t : ℂ) * (∏ i : Fin 3, localState t i (x i) (y i))) =
      (marginalNat x y : ℂ) / 4200 := by
  have h := congrArg GaussianInt.toComplex (rawMixture_eq x y)
  simp only [rawMixture, map_sum, map_mul, map_prod, map_natCast, map_ofNat] at h
  calc
    _ = (∑ t : Mixture, (weightNat t : ℂ) *
        (∏ i : Fin 3, GaussianInt.toComplex (matrixInt t i (x i) (y i)))) /
        (537600 * 125) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      simp only [weight, localState, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    _ = _ := by rw [h]; ring

noncomputable def componentIndex : Fin (Fintype.card Mixture) ≃ Mixture :=
  (Fintype.equivFin Mixture).symm

theorem component_weight_sum : (∑ t, weight (componentIndex t)) = 1 :=
  (Fintype.sum_equiv componentIndex _ _ (fun _ => rfl)).trans weight_sum

theorem component_entries (x y : Kept → Fin 2) :
    (∑ a : Lost → Fin 2, source (combine a x) (combine a y) /
      (∑ z : Fin 9 → Fin 2, source z z)) =
      ∑ t, (weight (componentIndex t) : ℂ) *
        ∏ i : Kept, localState (componentIndex t) (kept.symm i) (x i) (y i) := by
  rw [marginal_value, ← mixture_value]
  refine (Fintype.sum_equiv componentIndex _ _ ?_).symm
  intro t
  congr 1

end MixedCertificate
