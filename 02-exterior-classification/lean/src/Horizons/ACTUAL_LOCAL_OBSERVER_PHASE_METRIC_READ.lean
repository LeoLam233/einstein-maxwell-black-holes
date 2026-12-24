import TOD6_HORIZON_ACTUAL_AUX_NULL_PHASE_COMPACT_ON_BUFFER
import TOD6_HORIZON_ACTUAL_AUX_NULL_METRIC_PHYSICAL_RECHART
import TOD6_HORIZON_GENERATOR_ACTUAL_OBSERVER_COMPACT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A chosen observer needs to be timelike only on the actual
compact phase buffer, not on the entire ambient manifold. -/
theorem actual_chart_cone_with_local_observer (g : MetricField M)
    (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (p : M) {C : Set SpaceTimeModel}
    (hC : C ⊆ (extChartAt STModel p).target)
    (hV : ContinuousOn (writtenTime V p) C)
    (ht : ∀ z ∈ C, g ((extChartAt STModel p).symm z)
      (V ((extChartAt STModel p).symm z)) (V ((extChartAt STModel p).symm z)) < 0) :
    ChartCone (coordTensor g p) C (writtenTime V p) := by
  let e := extChartAt STModel p
  refine ⟨actualRegularWrittenMetric g hg hL p hC,actualWritten_regularSpray g hg hL p hC,hV,?_,?_⟩
  · intro x hx
    have he := physicalPairing_inverse_chart g p x (hC hx) (V (e.symm x)) (V (e.symm x))
    exact lt_of_eq_of_lt ((chartB_physical g p x _ _).trans he) (ht x hx)
  · intro x hx k v hne hkk hkv
    let J : SpaceTimeModel →L[ℝ] TVec (e.symm x) := mfderiv STModel STModel e.symm x
    have hinj : Function.Injective J := (actualWrittenInverseDerivative_bijective p x (hC hx)).1
    have hk : J k ≠ 0 := fun h => hne (hinj (h.trans J.map_zero.symm))
    rw [chartB_physical] at hkk hkv ⊢
    exact actualLorentz_causalPerp_nonnegative g hL (e.symm x) (J k) (J v) hk hkk hkv

/-- Direct comparison of the actual auxiliary form and its native
written coefficients in an arbitrary original chart. -/
theorem ClassificationInput.original_auxiliary_null_metric_read_pair
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M) → TVec x)
    (p x : M) (hx : x ∈ (extChartAt STModel p).source)
    (v w : TVec x) :
    H.originalAuxiliaryNullMetric V p (extChartAt STModel p x)
      (chartForward p x v) (chartForward p x w) =
      horizon_auxiliary_observer_form (H.g x) (V x) v w := by
  have he : writtenTime V p (extChartAt STModel p x) = chartForward p x (V x) :=
    horizon_frame_written_generator_physical_read V p x hx
  unfold ClassificationInput.originalAuxiliaryNullMetric
  rw [he]
  apply horizon_auxiliary_observer_form_same_tensor
  intro a b
  rw [chartB_read_at_source H.g p x hx]
  exact congrArg₂ (fun v w : TVec x => H.g x v w)
    (chartBackward_forward p x hx a) (chartBackward_forward p x hx b)

end
end EMClassification
#print axioms EMClassification.actual_chart_cone_with_local_observer
#print axioms EMClassification.ClassificationInput.original_auxiliary_null_metric_read_pair
