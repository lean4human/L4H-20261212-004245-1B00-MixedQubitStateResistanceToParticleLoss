import Target
import Mixture

open MixedCertificate

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  have hc : losses.card = 6 := by decide
  have hthreshold := (h 9 6 (by omega) (by omega)).2.1 losses hc
  apply hthreshold
  refine ⟨Fintype.card Mixture, weight ∘ componentIndex,
    (fun t i => localState (componentIndex t) (kept.symm i)), ?_, component_weight_sum, ?_, ?_⟩
  · intro t
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro t i
    exact ⟨local_hermitian _ _, local_trace _ _, local_positive _ _⟩
  · intro x y
    change (∑ a : Lost → Fin 2, source (combine a x) (combine a y) /
      (∑ z : Fin 9 → Fin 2, source z z)) = _
    exact component_entries x y
