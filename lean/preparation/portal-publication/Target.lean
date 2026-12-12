import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ N m : ℕ, 0 < m → m + 2 ≤ N →
      let localDensity : Matrix (Fin 2) (Fin 2) ℂ → Prop := fun A =>
        (∀ a b : Fin 2, A a b = star (A b a)) ∧
        (Finset.univ.sum (fun a : Fin 2 => A a a) = 1) ∧
        (∀ v : Fin 2 → ℂ,
          0 ≤ (Finset.univ.sum (fun a : Fin 2 =>
            Finset.univ.sum (fun b : Fin 2 => star (v a) * A a b * v b))).re)
      let fullySeparable :
          (J : Finset (Fin N)) →
            Matrix ({i : Fin N // i ∉ J} → Fin 2) ({i : Fin N // i ∉ J} → Fin 2) ℂ →
            Prop :=
        fun J rho =>
          ∃ (r : ℕ) (p : Fin r → ℝ)
              (A : Fin r → {i : Fin N // i ∉ J} → Matrix (Fin 2) (Fin 2) ℂ),
            (∀ t, 0 ≤ p t) ∧
            (Finset.univ.sum p = 1) ∧
            (∀ t i, localDensity (A t i)) ∧
            (∀ x y, rho x y = Finset.univ.sum (fun t : Fin r =>
              (p t : ℂ) * Finset.univ.prod (fun i : {i : Fin N // i ∉ J} =>
                A t i (x i) (y i))))
      let supports := (Finset.univ : Finset (Fin N)).powersetCard (N - m)
      let branch : Finset (Fin N) → (Fin N → Fin 2) → ℂ := fun S x =>
        (if x = (fun _ => 0) then (m : ℂ) + 1 else 0) +
        (if x = (fun i => if i ∈ S then 1 else 0) then 1 else 0)
      let numerator : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun x y =>
        supports.sum (fun S => branch S x * star (branch S y))
      let trace := Finset.univ.sum (fun z : Fin N → Fin 2 => numerator z z)
      let marginal :
          (J : Finset (Fin N)) →
            Matrix ({i : Fin N // i ∉ J} → Fin 2) ({i : Fin N // i ∉ J} → Fin 2) ℂ :=
        fun J x y =>
          let combine (lost : {i : Fin N // i ∈ J} → Fin 2)
              (kept : {i : Fin N // i ∉ J} → Fin 2) : Fin N → Fin 2 :=
            fun i => if h : i ∈ J then lost ⟨i, h⟩ else kept ⟨i, h⟩
          Finset.univ.sum (fun a : {i : Fin N // i ∈ J} → Fin 2 =>
            numerator (combine a x) (combine a y) / trace)
      (¬ fullySeparable ∅ (marginal ∅)) ∧
      (∀ J : Finset (Fin N), J.card = m → ¬ fullySeparable J (marginal J)) ∧
      (∀ J : Finset (Fin N), J.card = m + 1 → fullySeparable J (marginal J))
