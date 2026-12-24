import TOD6_HORIZON_GENERATOR_ACTUAL_INTRINSIC_ARC_CANONICAL_EXP
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_BOX_DETA_NO_EXTRA_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- The local IVP of the pulled-back true metric is identically the
original physical Exp on its entire admitted domain, not just to
first order at rest. This transports clock derivatives without a
separate model exponential. -/
theorem ClassificationInput.other_end_actual_original_exp_is_identically_the_same_affine_ivp_on_its_admitted_domain
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z L
    let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
    ∀ A:ActualChartIVP G O o,∀ q∈A.domain,
      H.actualExpPhase (phaseOut p (horizonActualAffinePhase z L q)) =
        phaseOut p (horizonActualAffinePhase z L (A.unitArc q 1)) ∧
      e (H.actualExpBase (phaseOut p (horizonActualAffinePhase z L q)))=z+L (A.exp q) := by
  dsimp only
  intro A q hq
  let e:=extChartAt STModel p
  let G₀:=coordTensor H.g p
  let G:=nullFluxBoxMetric G₀ z L
  let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
  let c:=A.unitArc q
  let f:=horizonActualAffinePhase z L ∘ c
  have hc : TrueGeodesicArc G O c (Icc (0:ℝ) 1) :=
    fun t ht => A.unitArc_true hq t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩
  have hData (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      MetricJetAt G₀ (z+L (c t).1) ∧ (G₀ (z+L (c t).1)).det<0 ∧ MetricJetAt G (c t).1 ∧
      ∀ u v,chartB G₀ (z+L (c t).1) u v=chartB G₀ (z+L (c t).1) v u := by
    have hw : z+L (c t).1∈e.target := (hc t ht).1
    exact ⟨actualMetricJetAt H.g H.g_smooth p _ hw,actualWritten_lorentz_det_negative H.g H.lorentz p hw,
      (H.actual_horizon_affine_connection_and_jet p z L hw).2,chartB_symm H.g H.lorentz p _⟩
  have hf : TrueGeodesicArc G₀ e.target f (Icc (0:ℝ) 1) :=
    horizon_actual_affine_phase_true_geodesic G₀ z L e.target (Icc (0:ℝ) 1) c
      (coordTensor_symm H.g H.lorentz p) hc hData
  have hP : H.Flight 1 (phaseOut p (horizonActualAffinePhase z L q)) (phaseOut p (f 1)) := by
    refine ⟨zero_le_one,phaseOut p ∘ f,?_,rfl,fun t ht => H.geoAt_out (hf t ht).1 (hf t ht).2⟩
    change phaseOut p (horizonActualAffinePhase z L (A.unitArc q 0))=_
    rw [A.unitArc_zero]
  have hE := H.actualExpPhase_eq_of_true_flight hP
  refine ⟨hE,?_⟩
  change e (H.actualExpPhase (phaseOut p (horizonActualAffinePhase z L q))).1=_
  rw [hE]
  change e (e.symm (z+L (A.unitArc q 1).1))=_
  have hO : z+L (A.unitArc q 1).1∈e.target := (hc 1 ⟨zero_le_one,le_rfl⟩).1
  rw [e.right_inv hO,A.unitArc_one hq]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_exp_is_identically_the_same_affine_ivp_on_its_admitted_domain
