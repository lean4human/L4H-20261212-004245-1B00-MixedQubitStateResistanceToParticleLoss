import Mathlib

namespace MixedCertificate

open scoped BigOperators ComplexConjugate

def losses : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => i.val < 6)

@[simp] theorem mem_losses (i : Fin 9) : i ∈ losses ↔ i.val < 6 := by
  simp [losses]

abbrev Kept := {i : Fin 9 // i ∉ losses}
abbrev Lost := {i : Fin 9 // i ∈ losses}

def kept : Fin 3 ≃ Kept :=
  { toFun := fun i => ⟨⟨i.val + 6, by omega⟩, by
      rw [mem_losses]
      change ¬ i.val + 6 < 6
      omega
    ⟩
    invFun := fun i => ⟨i.val.val - 6, by have hi := i.val.isLt; omega⟩
    left_inv := by intro i; ext; simp
    right_inv := by
      intro i
      have h := i.property
      rw [mem_losses] at h
      apply Subtype.ext
      apply Fin.ext
      change i.val.val - 6 + 6 = i.val.val
      omega }

def project (x : Fin 9 → Fin 2) : Fin 3 → Fin 2 := fun i => x (kept i).val

def word (s : Finset (Fin 9)) (i : Fin 9) : Fin 2 :=
  if i ∈ s then 1 else 0

def lostWord (s : Finset (Fin 9)) : Lost → Fin 2 := fun i => word s i

def supportSets : Finset (Finset (Fin 9)) := (Finset.univ : Finset (Fin 9)).powersetCard 3

noncomputable def branch (s : Finset (Fin 9)) (x : Fin 9 → Fin 2) : ℂ := by
  classical
  exact (if x = (fun _ => 0) then ((6 : ℕ) : ℂ) + 1 else 0) +
    (if x = (fun i => if i ∈ s then 1 else 0) then 1 else 0)

noncomputable def source (x y : Fin 9 → Fin 2) : ℂ :=
  ∑ s ∈ supportSets, branch s x * star (branch s y)

def combine (a : Lost → Fin 2) (x : Kept → Fin 2) (i : Fin 9) : Fin 2 :=
  if hi : i ∈ losses then a ⟨i, hi⟩ else x ⟨i, hi⟩

theorem combine_eq (a : Lost → Fin 2) (x : Kept → Fin 2) (s : Finset (Fin 9)) :
    combine a x = word s ↔ a = lostWord s ∧ (x ∘ kept) = project (word s) := by
  constructor
  · intro h
    constructor
    · funext i
      simpa [combine, lostWord, i.property] using congrFun h i.val
    · funext i
      simpa [combine, project, Function.comp_def, (kept i).property] using congrFun h (kept i).val
  · rintro ⟨ha, hx⟩
    funext i
    by_cases hi : i ∈ losses
    · simpa [combine, lostWord, hi] using congrFun ha ⟨i, hi⟩
    · have he := kept.apply_symm_apply ⟨i, hi⟩
      simpa [combine, project, Function.comp_def, hi, he] using
        congrFun hx (kept.symm ⟨i, hi⟩)

theorem word_injective : Function.Injective word := by
  intro s t h
  ext i
  have hi := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [word]

theorem projector_algebra (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    ((if a then ((6 : ℕ) : ℂ) + 1 else 0) + (if b then 1 else 0)) *
        star ((if c then ((6 : ℕ) : ℂ) + 1 else 0) + (if d then 1 else 0)) =
      (if a ∧ c then 49 else 0) + (if a ∧ d then 7 else 0) +
      (if b ∧ c then 7 else 0) + (if b ∧ d then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    norm_num [ha, hb, hc, hd]

theorem branch_projector (s : Finset (Fin 9)) (x y : Fin 9 → Fin 2) :
    branch s x * star (branch s y) =
      (if x = word ∅ ∧ y = word ∅ then 49 else 0) +
      (if x = word ∅ ∧ y = word s then 7 else 0) +
      (if x = word s ∧ y = word ∅ then 7 else 0) +
      (if x = word s ∧ y = word s then 1 else 0) := by
  classical
  have he : word ∅ = (fun _ => 0) := by funext i; simp [word]
  have hs : word s = (fun i => if i ∈ s then 1 else 0) := by
    funext i
    simp only [word]
  rw [he, hs]
  unfold branch
  exact projector_algebra _ _ _ _

theorem trace_value : (∑ z : Fin 9 → Fin 2, source z z) = 4200 := by
  classical
  unfold source
  rw [Finset.sum_comm]
  have hbranch (s : Finset (Fin 9)) (hs : s ∈ supportSets) :
      (∑ z : Fin 9 → Fin 2, branch s z * star (branch s z)) = 50 := by
    have hne : word s ≠ word ∅ := by
      intro e
      have h := word_injective e
      simp [supportSets, h] at hs
    have hd (z : Fin 9 → Fin 2) : branch s z * star (branch s z) =
        (if z = word ∅ then 49 else 0) + (if z = word s then 1 else 0) := by
      rw [branch_projector]
      by_cases h0 : z = word ∅ <;> by_cases h1 : z = word s
      · exact (hne (h1.symm.trans h0)).elim
      · simp [h0, hne.symm]
      · simp [h1, hne]
      · simp [h0, h1]
    simp only [hd, Finset.sum_add_distrib]
    simp
    norm_num
  calc
    _ = ∑ _s ∈ supportSets, (50 : ℂ) := Finset.sum_congr rfl hbranch
    _ = 4200 := by
      have hc : Nat.choose 9 3 = 84 := by decide
      norm_num [supportSets, Finset.card_powersetCard, hc]

def entry (s t : Finset (Fin 9)) (x y : Fin 3 → Fin 2) : Bool :=
  (decide (lostWord s = lostWord t)) &&
    (decide (x = project (word s))) && (decide (y = project (word t)))

-- A cross term survives precisely when its two branches agree on all lost sites.
theorem rawEntry (s t : Finset (Fin 9)) (x y : Kept → Fin 2) (c : ℂ) :
    (∑ a : Lost → Fin 2, if combine a x = word s ∧ combine a y = word t
      then c else 0) = if entry s t (x ∘ kept) (y ∘ kept) then c else 0 := by
  classical
  have hcond (a : Lost → Fin 2) :
      (combine a x = word s ∧ combine a y = word t) ↔
        a = lostWord s ∧ entry s t (x ∘ kept) (y ∘ kept) = true := by
    simp only [combine_eq, entry, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha, hx⟩, hb, hy⟩
      exact ⟨ha, ⟨ha.symm.trans hb, hx⟩, hy⟩
    · rintro ⟨ha, ⟨hst, hx⟩, hy⟩
      exact ⟨⟨ha, hx⟩, ha.trans hst, hy⟩
  simp only [hcond]
  by_cases h : entry s t (x ∘ kept) (y ∘ kept) = true
  · simp [h]
  · simp [h]

def marginalNat (x y : Fin 3 → Fin 2) : ℕ :=
  ∑ s ∈ supportSets,
    ((if entry ∅ ∅ x y then 49 else 0) +
    (if entry ∅ s x y then 7 else 0) +
    (if entry s ∅ x y then 7 else 0) +
    (if entry s s x y then 1 else 0))

theorem marginal_value (x y : Kept → Fin 2) :
    (∑ a : Lost → Fin 2, source (combine a x) (combine a y) /
        (∑ z : Fin 9 → Fin 2, source z z)) =
      (marginalNat (x ∘ kept) (y ∘ kept) : ℂ) / 4200 := by
  classical
  rw [trace_value, ← Finset.sum_div]
  congr 1
  unfold source marginalNat
  rw [Finset.sum_comm]
  push_cast
  apply Finset.sum_congr rfl
  intro s _
  simp only [branch_projector, Finset.sum_add_distrib, rawEntry]

end MixedCertificate
