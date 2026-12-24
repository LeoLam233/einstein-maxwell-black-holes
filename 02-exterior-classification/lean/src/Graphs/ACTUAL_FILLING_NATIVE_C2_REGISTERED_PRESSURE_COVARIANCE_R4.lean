import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SYMBOL_WEIGHT_SAME_PHYSICAL_SCALAR_R4

/-! The genuine normalized current's own pressure is a scalar
on the orbit base. Registration alone gives covariance; the
extra smoothness used by the linearized operator is only
that of the actual already smooth graph. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

def ActualFillingC2RegisteredGraphData.writtenPressure {A : ActualSpatialMetricAtlas B}
    (u : ActualFillingC2RegisteredGraphData A) (p : B) (y : SpaceModel) : ℝ :=
  stationaryGraphPressure (u.G p) (u.slope p) (u.read p y)

set_option maxHeartbeats 1500000 in
theorem ActualFillingC2RegisteredGraphData.writtenPressure_same_physical_point
    {A : ActualSpatialMetricAtlas B} (u : ActualFillingC2RegisteredGraphData A)
    (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
    u.writtenPressure p (A.chart p x)=u.writtenPressure q (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let J := actualSpatialJacobian (A.transition p q) y
  let T := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let a := actualFillingTimeGraphConormal (u.slope q (u.read q z))
  let c := actualFillingTimeGraphConormal (u.slope p (u.read p y))
  let G := u.G q (u.read q z)
  let H := u.G p (u.read p y)
  have N := u.negative p y ((A.chart p).map_source X.1)
  have m : H=T.transpose*G*T := u.metricChange p q x X
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro Z
    change H.det<0 at N
    rw [m,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      show T.det=J.det from actualFilling_stationary_block_determinant J,Z,zero_mul,zero_mul] at N
    exact (lt_irrefl _ N)
  have gU : IsUnit G.det := isUnit_iff_ne_zero.mpr (u.negative q z ((A.chart q).map_source X.2)).ne
  have tK : T*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ jU,actualFilling_stationary_block_one]
  have f : c=T.transpose.mulVec a := by
    unfold c
    rw [show u.slope p (u.read p y)=J.transpose.mulVec (u.slope q (u.read q z)) from u.slopeChange p q x X]
    exact (actualFilling_stationary_block_conormal_pull_same J (u.slope q (u.read q z))).symm
  have F : H⁻¹=K*G⁻¹*K.transpose := by
    rw [m]
    exact actualFilling_stationary_written_inverse_pull J G jU gU
  calc
    _ = -(c ⬝ᵥ H⁻¹.mulVec c) := actualFilling_true_pressure_same_full_conormal_quadratic (u.G p)
      (u.slope p) (u.read p y) (u.inverseSymmetric p y ((A.chart p).map_source X.1))
    _ = -(a ⬝ᵥ G⁻¹.mulVec a) := by
      rw [f,F]
      exact (actualFilling_stationary_norm_pressure_transport T K G⁻¹ a tK).2
    _ = _ := (actualFilling_true_pressure_same_full_conormal_quadratic (u.G q) (u.slope q)
      (u.read q z) (u.inverseSymmetric q z ((A.chart q).map_source X.2))).symm

theorem ActualFillingC2RegisteredGraphData.physical_symbol_weight_is_same_regular
    [ChartedSpace SpaceModel B] {A H : ActualSpatialMetricAtlas B} (HC : ∀ p,H.chart p=A.chart p)
    (u : ActualFillingC2RegisteredGraphData A)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (P : ∀ p,ContDiffOn ℝ ∞ (u.writtenPressure p) (A.chart p).target) :
    let w := actualFillingNativePhysicalSymbolWeight A H u.writtenPressure
    (∀ p y,y∈(A.chart p).target→w ((A.chart p).symm y)=
      actualFillingNativeWrittenSymbolWeight A H u.writtenPressure p y) ∧
    (∀ x,0<w x) ∧ ContMDiff CutModel 𝓘(ℝ) ∞ w :=
  actualFilling_native_symbol_weight_same_written_positive_smooth A H HC hq
    u.writtenPressure P u.pressure u.writtenPressure_same_physical_point

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.writtenPressure_same_physical_point
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.physical_symbol_weight_is_same_regular
