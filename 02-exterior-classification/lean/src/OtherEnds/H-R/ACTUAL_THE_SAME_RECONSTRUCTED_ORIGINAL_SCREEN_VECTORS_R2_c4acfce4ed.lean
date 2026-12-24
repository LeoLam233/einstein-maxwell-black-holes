import TOD6_HORIZON_GENERATOR_ACTUAL_SMALL_EXP_PRESERVES_SAME_SHEET_R2
import TOD6_ACTUAL_HORIZON_BOX_FRONTIER_GRAPH_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- A first screen launch assembled in one affine graph is the original
physical joint tangent phase, with precisely the two chosen physical screen
vectors and coefficients. No unrelated written exponential enters. -/
theorem other_end_actual_written_first_launch_of_the_reconstructed_screen_is_exactly_the_prescribed_physical_phase
    (D:H.ActualHorizonGraphBox p V) (q:M) (hq:q∈(extChartAt STModel p).source)
    (x:SpaceModel) (u v:TVec q) :
    let e := extChartAt STModel p
    let X := fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
    let σ := fun w:TVec q => nullAreaGraphProjection (D.L.symm (chartForward p q w))
    e q=e p+D.L (X x) →
      fderiv ℝ X x (σ u)=D.L.symm (chartForward p q u) →
      fderiv ℝ X x (σ v)=D.L.symm (chartForward p q v) →
      ∀ β:ℝ×ℝ, phaseOut p (horizonActualAffinePhase (e p) D.L
        (X x,fderiv ℝ X x (β.1 • σ u+β.2 • σ v)))=(q,β.1 • u+β.2 • v) := by
  dsimp only
  intro hb hu hv β
  let e := extChartAt STModel p
  let X := fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let σ := fun w:TVec q => nullAreaGraphProjection (D.L.symm (chartForward p q w))
  let L := D.L
  have h : horizonActualAffinePhase (e p) L
      (X x, fderiv ℝ X x (β.1 • σ u+β.2 • σ v))=phaseIn p (q,β.1 • u+β.2 • v) := by
    apply Prod.ext
    · exact hb.symm
    · change L (fderiv ℝ X x (β.1 • σ u+β.2 • σ v))=chartForward p q (β.1 • u+β.2 • v)
      change fderiv ℝ X x (σ u)=L.symm (chartForward p q u) at hu
      change fderiv ℝ X x (σ v)=L.symm (chartForward p q v) at hv
      simp only [map_add,map_smul,hu,hv,L.apply_symm_apply]
  exact (congrArg (phaseOut p) h).trans (phaseOut_in p (z:=(q,β.1 • u+β.2 • v)) hq)

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_written_first_launch_of_the_reconstructed_screen_is_exactly_the_prescribed_physical_phase
