import C30RLead14PhysicalRegraphGeometryR3
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_TILTED_MAXIMAL_RESIDUAL_IS_ZERO_DIVERGENCE_OF_ITS_OWN_EXTENSION_NORMAL_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_WEAK_DERIVATIVE_R2

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- In the genuine tilted chart the physical maximal gauge gives the
written jet equation as well as following from it. The frozen time
source must be retained: the tilted vertical need not be Killing. -/
theorem c30rLead14_true_tilted_residual_iff_its_written_normal_divergence
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (u₁ : DifferentiableAt ℝ u x) (u₂ : DifferentiableAt ℝ (fderiv ℝ u) x) :
    let z := actualAxisRepack.symm (u x,x)
    let p := actualGraphVerticalPhysicalSlope u
    let F := fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
    MetricJetAt G z →
    (G z).transpose=G z → (G z).det<0 →
    MetricJetAt (fun y=>(G y)⁻¹) z →
    (∀ i,DifferentiableAt ℝ (fun y=>p y i) z) →
    0<stationaryGraphPressure G p z →
    (∀ i,DifferentiableAt ℝ (F i) (actualGraphFullJetDisplay u x)) →
    (actualGraphTiltedWrittenJetResidual F (actualGraphVerticalOriginalLowerSource G)
      (actualGraphFullJetDisplay u x) (graphCoreHessian u x)=0 ↔
      chartVectorDivergence G (stationaryGraphNormalCoord G p) z=0) := by
  intro z p F gM sym neg inv pD pos fD
  refine ⟨actualGraph_the_same_tilted_classical_jet_residual_reads_zero_original_ambient_normal_divergence
    G u x u₁ u₂ gM sym neg inv pD pos fD,?_⟩
  intro div
  let Q := actualGraphVerticalPhysicalFlux G p
  have qD (i : Ix4) : DifferentiableAt ℝ (Q i) (u x,x) := by
    let V := fun q=>chartVolumeDensity G q*stationaryGraphNormalCoord G p q i
    change DifferentiableAt ℝ (V∘actualAxisRepack.symm) (u x,x)
    exact ((chartVolume_differentiable G z gM neg).mul
      (stationaryGraphNormalCoord_differentiable G p z inv pD pos i)).comp (u x,x)
      actualAxisRepack.symm.differentiableAt
  have E (i : Ix3) : (Q i.succ∘actualGraphVerticalRead u)=F i∘actualGraphFullJetDisplay u := by
    funext y
    exact actualGraph_frozen_jet_flux_same_true_regraph_slope G u i.succ y (u y)
  have src : actualGraphVerticalSource Q u x=actualGraphVerticalOriginalLowerSource G (actualGraphFullJetDisplay u x) :=
    actualGraph_regraph_original_time_source_from_same_full_jet G u x qD
  have law := (actualGraph_vertical_native_spacetime_div_is_same_written_inhomogeneous_graph
    G p u x u₁ gM sym neg inv pD pos).mp div
  change (∑ i : Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead u) x)=
    actualGraphVerticalSource Q u x at law
  simp_rw [E,src] at law
  rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation
    F (actualGraphVerticalOriginalLowerSource G) u x u₁ u₂ fD]
  exact sub_eq_zero.mpr law

set_option maxHeartbeats 0 in
/-- Native weak equation on every true compactly supported test, from
the actual local divergence identity. Integrability follows from
local smoothness and support; no extra boundary term is required. -/
theorem c30rLead14_same_classical_graph_law_has_its_exact_compact_weak_form
    (O : Opens SpaceModel) (F : SpaceModel → Ix3 → ℝ) (S : SpaceModel → ℝ)
    (FC : ∀ i,ContDiffOn ℝ ∞ (fun x=>F x i) O)
    (SC : ContDiffOn ℝ ∞ S O)
    (law : ∀ x∈O,(∑ i : Ix3,chartDirectional (endUnitAxis i) (fun y=>F y i) x)=S x)
    (φ : SpaceModel → ℝ) (T : SmoothLocalTest O φ) :
    (∫ x,stationaryGraphWeakIntegrand F S φ x) = 0 := by
  let P (i : Ix3) := chartDirectional (endUnitAxis i) (fun y=>F y i)
  let A (i : Ix3) (x : SpaceModel) := F x i * chartDirectional (endUnitAxis i) φ x
  let Q (i : Ix3) (x : SpaceModel) := φ x * P i x
  have AInt (i : Ix3) : Integrable (A i) volume := by
    have FI : LocallyIntegrableOn (fun x=>F x i) O (volume : Measure SpaceModel) := (FC i).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
    simpa only [A,mul_comm] using (T.directional (endUnitAxis i)).integrable_mul FI
  have QInt (i : Ix3) : Integrable (Q i) volume := by
    have C : ContinuousOn (P i) O :=
      (((FC i).fderiv_of_isOpen O.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const)
    exact T.integrable_mul (C.locallyIntegrableOn O.isOpen.measurableSet)
  have SI : Integrable (fun x=>S x*φ x) volume := by
    simpa only [mul_comm] using T.integrable_mul
      (SC.continuousOn.locallyIntegrableOn O.isOpen.measurableSet)
  have d (i : Ix3) : (∫ x,Q i x) = -(∫ x,A i x) := by
    have E := actualFilling_native_local_smooth_weak_derivative O (fun y=>F y i) (FC i)
      (endUnitAxis i) φ T
    simpa only [Q,P,A,mul_comm] using E
  have source : (∫ x,S x * φ x) = ∑ i : Ix3,∫ x,Q i x := by
    calc
      _ = ∫ x,∑ i : Ix3,Q i x := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x=>by
          change S x*φ x = ∑ i : Ix3,φ x*P i x
          rw [←Finset.mul_sum]
          by_cases X : x∈O
          · rw [←law x X]
            unfold P
            ring
          · have v : φ x=0 := image_eq_zero_of_notMem_tsupport (fun e=>X (T.2.2 e))
            simp [v])
      _ = _ := integral_finsetSum Finset.univ (fun i _=>QInt i)
  change (∫ x,(∑ i : Ix3,A i x)+S x*φ x)=0
  rw [integral_add (integrable_finsetSum _ (fun i _=>AInt i)) SI,source,
    integral_finsetSum _ (fun i _=>AInt i)]
  simp_rw [d]
  rw [Finset.sum_neg_distrib,add_neg_cancel]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_tilted_residual_iff_its_written_normal_divergence
#print axioms EMClassification.Tod4.c30rLead14_same_classical_graph_law_has_its_exact_compact_weak_form
