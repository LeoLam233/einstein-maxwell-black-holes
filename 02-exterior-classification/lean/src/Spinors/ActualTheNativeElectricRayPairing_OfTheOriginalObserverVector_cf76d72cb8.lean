import integration_tod3.SpinActualReflectionTransportSquare
import integration_tod3.SpinActualAnInvolutivePhysicalIsometryTransportsOnlyTheOriginalSpatialObserverWithNoChoiceOfChart
import integration_tod3.SpinActualReflectedMarkedRays

/-! The original E₊ is a single geometric spatial observer, not a second
Maxwell field. Both the true ray velocity and this observer are pushed by
the same derivative. Its real coefficient on the reflected ray is therefore
the original value, regardless of the orientation of the reflecting map. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem actual_native_electric_pairing_agrees_when_both_vectors_are_pushed_by_the_same_physical_isometry
    (h g : SpatialCov2) (T : SpaceModel→SpaceModel) (x V w : SpaceModel)
    (sy : ∀ i j,h x i j=h x j i) (sy' : ∀ i j,g (T x) i j=g (T x) j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (pos' : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g (T x)) v)
    (metric : h x=actualNativeSpatialMetricPull g T x)
    (E E' : SpaceModel→Tangent)
    (read : E x=(actualSpinCoframe (h x)).mulVec V.ofLp)
    (read' : E' (T x)=(actualSpinCoframe (g (T x))).mulVec (fderiv ℝ T x V).ofLp) :
    actualNativeElectricCoefficient g E' (T x) (fderiv ℝ T x w)=
      actualNativeElectricCoefficient h E x w := by
  let A := actualSpinCoframe (h x)
  let B := actualSpinCoframe (g (T x))
  let J := actualSpatialTransferMatrix (fderiv ℝ T x)
  have AA : A.transpose*A=h x := (actual_spin_coframe_gram_positive (h x) sy pos).1
  have BB : B.transpose*B=g (T x) := (actual_spin_coframe_gram_positive (g (T x)) sy' pos').1
  have M : h x=J.transpose*g (T x)*J := metric
  have v : (fderiv ℝ T x V).ofLp=J.mulVec V.ofLp :=
    (actual_spatial_transfer_vector (fderiv ℝ T x) V).symm
  have wv : (fderiv ℝ T x w).ofLp=J.mulVec w.ofLp :=
    (actual_spatial_transfer_vector (fderiv ℝ T x) w).symm
  have move (L : SpinRealMatrix) (a b : V3) : dot3 (L.mulVec a) b=dot3 a (L.transpose.mulVec b) := by
    simpa only [Matrix.transpose_transpose] using SpinEnd.actual_spin_transpose_pairing_mulVec L.transpose a b
  rw [SpinEnd.actual_spin_native_electric_reads_moving_vector,SpinEnd.actual_spin_native_electric_reads_moving_vector,
    read,read',v,wv]
  change 2*dot3 (B.mulVec (J.mulVec V.ofLp)) (B.mulVec (J.mulVec w.ofLp))=
    2*dot3 (A.mulVec V.ofLp) (A.mulVec w.ofLp)
  congr 1
  calc
    _=dot3 (J.mulVec V.ofLp) ((g (T x)).mulVec (J.mulVec w.ofLp)) := by
      rw [move,Matrix.mulVec_mulVec,BB]
    _=dot3 V.ofLp ((J.transpose*g (T x)*J).mulVec w.ofLp) := by
      rw [move,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    _=_ := by rw [←M,move,Matrix.mulVec_mulVec,AA]

#print axioms actual_native_electric_pairing_agrees_when_both_vectors_are_pushed_by_the_same_physical_isometry
end
end EMClassification.Tod3.SpinClifford
