import TOD6_HORIZON_GENERATOR_UNIFORM_ANNULUS_EXCLUSION
import INPUT_FOUNDATION

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The compact family of actual normalized frames pays a uniform strict
barrier at the entire swept tube. This needs continuity of the real
stationary square, not any uniform timelikeness of T on the horizon. -/
theorem ClassificationInput.horizon_generator_tube_disjoint_fixed_line
    (H : ClassificationInput (M:=M) (S:=S))
    {E B : Type*} [NormedAddCommGroup E] [TopologicalSpace B] [CompactSpace B]
    (ψ : E × B → M) (ℓ : ℝ → M) (χ : ℝ) (hχ : 0 < χ)
    (hCont : Continuous (fun z : E × B => H.g (ψ z) (H.T (ψ z)) (H.T (ψ z))))
    (hCenter : ∀ b, 0 ≤ H.g (ψ (0,b)) (H.T (ψ (0,b))) (H.T (ψ (0,b))))
    (hLine : ∀ s, H.g (ℓ s) (H.T (ℓ s)) (H.T (ℓ s)) = -χ) :
    ∃ ε > 0, ∀ x : E, ‖x‖ < ε → ∀ b,
      -χ/2 < H.g (ψ (x,b)) (H.T (ψ (x,b))) (H.T (ψ (x,b))) ∧
      ∀ s, ψ (x,b) ≠ ℓ s := by
  let Y := fun z : E × B => H.g (ψ z) (H.T (ψ z)) (H.T (ψ z))
  have hZ : IsClosed {z | Y z ≤ -χ/2} := isClosed_le hCont continuous_const
  have hz (b : B) : ((0:E),b) ∉ {z | Y z ≤ -χ/2} := by
    change ¬ Y (0,b) ≤ -χ/2
    have hb : 0 ≤ Y (0,b) := hCenter b
    linarith
  obtain ⟨ε,hε,hgood⟩ := horizonGenerator_uniform_annulus_exclusion _ hZ hz
  refine ⟨ε,hε,fun x hx b => ?_⟩
  have hX : -χ/2 < Y (x,b) := lt_of_not_ge (hgood x hx b)
  refine ⟨hX,fun s he => ?_⟩
  change -χ/2 < H.g (ψ (x,b)) (H.T (ψ (x,b))) (H.T (ψ (x,b))) at hX
  rw [he,hLine s] at hX
  linarith
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_tube_disjoint_fixed_line