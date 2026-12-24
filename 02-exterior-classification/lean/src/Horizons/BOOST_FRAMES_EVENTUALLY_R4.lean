import TOD6_HORIZON_POINTWISE_BOOST_TWO_SCREENS_R4
import TOD6_HORIZON_GAMMA_ESCAPE

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The true pointwise boost planes and screens can be selected
simultaneously at all sufficiently late returning indices. Earlier
terms are irrelevant to the eventual assertions and to the limit. -/
theorem horizon_boost_frames_eventually
    (hDim : Module.finrank ℝ E = 4)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℕ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x)
    (A : ℕ → E ≃ₗ[ℝ] E) (q : Fin 4 → E) (qT : ℕ → E)
    (hq : ∀ i j, B (q i) (q j) = if i=j then horizonLorentzFrameSign i else 0)
    (hMetric : ∀ᶠ j in atTop, (∀ x y, C j x y = C j y x) ∧
      (∀ x y, C j (A j x) (A j y) = B x y) ∧ C j (qT j) (qT j) = -1)
    (hγ : Tendsto (fun j => -C j (qT j) (A j (q 0))) atTop atTop) :
    let γ := fun j => -C j (qT j) (A j (q 0))
    let lam := fun j => γ j + Real.sqrt (γ j ^ 2-1)
    ∃ m n u v : ℕ → E, ∀ᶠ j in atTop,
      B (q 0) (m j) = 0 ∧ C j (qT j) (n j) = 0 ∧ B (m j) (m j) = 1 ∧ C j (n j) (n j) = 1 ∧
      B (q 0) (u j) = 0 ∧ B (q 0) (v j) = 0 ∧ B (m j) (u j) = 0 ∧ B (m j) (v j) = 0 ∧
      B (u j) (u j) = 1 ∧ B (v j) (v j) = 1 ∧ B (u j) (v j) = 0 ∧
      C j (qT j) (A j (u j)) = 0 ∧ C j (qT j) (A j (v j)) = 0 ∧
      C j (n j) (A j (u j)) = 0 ∧ C j (n j) (A j (v j)) = 0 ∧
      C j (A j (u j)) (A j (u j)) = 1 ∧ C j (A j (v j)) (A j (v j)) = 1 ∧
      C j (A j (u j)) (A j (v j)) = 0 ∧
      ∀ k a b : ℝ, (A j).symm (k • (qT j+n j) + a • A j (u j) + b • A j (v j)) =
        ((lam j)⁻¹*k) • (q 0+m j) + a • u j + b • v j := by
  classical
  let γ := fun j => -C j (qT j) (A j (q 0))
  let lam := fun j => γ j + Real.sqrt (γ j ^ 2-1)
  let R := fun j (m n u v : E) =>
      B (q 0) m = 0 ∧ C j (qT j) n = 0 ∧ B m m = 1 ∧ C j n n = 1 ∧
      B (q 0) u = 0 ∧ B (q 0) v = 0 ∧ B m u = 0 ∧ B m v = 0 ∧
      B u u = 1 ∧ B v v = 1 ∧ B u v = 0 ∧
      C j (qT j) (A j u) = 0 ∧ C j (qT j) (A j v) = 0 ∧
      C j n (A j u) = 0 ∧ C j n (A j v) = 0 ∧
      C j (A j u) (A j u) = 1 ∧ C j (A j v) (A j v) = 1 ∧
      C j (A j u) (A j v) = 0 ∧
      ∀ k a b : ℝ, (A j).symm (k • (qT j+n) + a • A j u + b • A j v) =
        ((lam j)⁻¹*k) • (q 0+m) + a • u + b • v
  let Z := fun j => ∃ m n u v, R j m n u v
  have hEx : ∀ᶠ j in atTop, Z j := by
    have hh := tendsto_atTop.mp hγ (2:ℝ)
    filter_upwards [hMetric,hh] with j hj ht
    exact horizon_pointwise_boost_two_screens hDim B (C j) hB hj.1 (A j) hj.2.1 q (qT j)
      hq hj.2.2 (lt_of_lt_of_le (by norm_num) ht)
  have hChoice (j : ℕ) : ∃ m n u v, Z j → R j m n u v := by
    by_cases h : Z j
    · obtain ⟨m,n,u,v,hQ⟩ := h
      exact ⟨m,n,u,v,fun _ => hQ⟩
    · exact ⟨0,0,0,0,fun g => (h g).elim⟩
  choose m n u v hChoice' using hChoice
  exact ⟨m,n,u,v,hEx.mono hChoice'⟩

end
end EMClassification
#print axioms EMClassification.horizon_boost_frames_eventually

