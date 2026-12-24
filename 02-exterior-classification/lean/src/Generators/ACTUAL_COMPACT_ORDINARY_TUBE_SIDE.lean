import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_TUBE_PATCHWISE_SIGN_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_LOCAL_TUBE_SIGN_FROM_WRITTEN_JET_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S P : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [TopologicalSpace P] [CompactSpace P]

/-- The original exterior side of the entire compact tube, assembled
from local genuine old horizon boxes with their own defining charts.
The defining graphs and writtens may change with the center frame. -/
theorem ClassificationInput.actual_compact_ordinary_tube_uniform_exterior_side
    (H : ClassificationInput (M:=M) (S:=S))
    (Ψ : ℝ × P → M)
    (hFrame : ∀ p₀ : P, ∃ p : M, ∃ V : Set M, ∃ D : H.ActualHorizonGraphBox p V,
      ∃ Y W : ℝ × P → SpaceTimeModel,
      ContinuousAt Y (0,p₀) ∧ Y (0,p₀) = 0 ∧ ContinuousAt W (0,p₀) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),p₀), Ψ q =
        (extChartAt STModel p).symm (extChartAt STModel p p + D.L (Y q))) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),p₀), HasDerivAt (fun t => Y (t,q.2)) (W q) q.1) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),p₀), DifferentiableAt ℝ (horizonActualGraphDefining D.b) (Y q)) ∧
      ContinuousAt (fderiv ℝ (horizonActualGraphDefining D.b)) 0 ∧
      fderiv ℝ (horizonActualGraphDefining D.b) 0 (W (0,p₀)) < 0 ∧
      (∀ᶠ z in 𝓝 p₀, horizonActualGraphDefining D.b (Y (0,z)) = 0)) :
    ∃ ε > (0:ℝ), ∀ p r, |r| < ε → (Ψ (r,p) ∈ H.outside ↔ 0 < r) := by
  apply horizon_actual_compact_tube_patchwise_sign Ψ H.outside
  intro p₀
  obtain ⟨p,V,D,Y,W,hY,hY₀,hW,hRep,hJet,hDeriv,hCont,hNeg,hZero⟩ := hFrame p₀
  exact horizon_actual_local_tube_side_from_written_radial_jet D p₀ Ψ Y W hY hY₀ hW
    hRep hJet hDeriv hCont hNeg hZero

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_compact_ordinary_tube_uniform_exterior_side
