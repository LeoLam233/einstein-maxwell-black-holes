import integration_tod3.SpinActualTheUnreflectedBookPaysItsTrueSpinDerivativeCostAndNotOnlyTheScalarTransportSquare
import integration_tod3.SpinActualTheOneAnchoredGenuineGrowingSequenceAutomaticallyBuildsEveryFinitePhysicalCoreOnTheWholeOriginalHalf
import integration_tod3.SpinActualSameFoldedMarkPaysNativePlus
import integration_tod3.SpinActualUnreflectedGrowingBookCoreSource

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_the_native_paired_electric_coefficient_of_the_two_true_divergence_fields_is_smooth_in_every_spatial_chart
    (E Z:RestActualSpatialDivergenceField A) (p:M)
    (sy:∀y∈(A.chart p).target,∀i j,A.metric p y i j=A.metric p y j i)
    (po:∀y∈(A.chart p).target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) (i:Ix3):
    ContDiffOn ℝ ∞ (fun y=>actualPhysicalTransportNativeEPlus E Z p y i) (A.chart p).target := by
  have C:=(actual_native_spin_frames_smooth _ _ (A.metricSmooth p) sy po).1
  have d:ContDiffOn ℝ ∞ (actualPhysicalTransportEPlusVector E Z p) (A.chart p).target:=
    (E.smooth p).sub ((Z.smooth p).const_smul (1/2:ℝ))
  have v (j:Ix3):ContDiffOn ℝ ∞ (fun y=>actualPhysicalTransportEPlusVector E Z p y j) (A.chart p).target:=
    (restActualSpatialAxisRead j).contDiff.comp_contDiffOn d
  change ContDiffOn ℝ ∞ (fun y=>∑j:Ix3,actualSpinCoframe (A.metric p y) i j*actualPhysicalTransportEPlusVector E Z p y j) _
  exact ContDiffOn.sum (fun j _=>(C i j).mul (v j))

theorem actual_spin_reading_EPlus_with_zero_auxiliary_shift_and_phase_is_the_original_electric_input (S:ActualPairSlot) (e:V3):
    EPlus S e 0 0=e := by
  have z:cross3 (0:V3) S.c=0:=by funext j;fin_cases j <;> simp [cross3]
  simp [EPlus,EStar,z]

theorem actual_spin_the_same_one_sided_physical_bulk_bounds_the_true_normalized_Dirac_derivative_in_every_chart_of_the_unaltered_metric
    (F:ActualC30RMarkedSpinLift A) (t R:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (τ:M→ℝ) (ψ:∀x,F.PhysicalFiber x)
    (ts:restActualSpatialWrittenSmooth A t) (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x) (Ψ:F.SmoothSection ψ)
    (sy:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (po:∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark:∀p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y] fun v=>actualPhysicalOrientedSpinCoframe (G.sigma p) (A.metric p v))
    (curv:∀p y,y∈(A.chart p).target→R ((A.chart p).symm y)=actualNativeFullScalarCurvature (A.metric p) y) :
    let v:=F.markedPhysicalSpinRegularizer τ ψ
    let vs:=(F.actual_marked_positive_regularizer_written_smooth τ ψ τs τp Ψ).1
    let J:=F.markedSpinEnergyDivergenceField τ ψ τs τp Ψ sm sy
    let K:=actualZeroSpatialDivergenceField A
    let W:=actualPairedWrittenPhysicalSwitch v (fun _=>0) t vs (fun _=>contDiffOn_const) ts E Z sy tr
    let P:=actualPhysicalPairedBulk W J K (F.markedSameSpinBookSource τ R ψ)
    ∀p y,y∈(A.chart p).target→
      let z:=markedSpinWrittenUnoriented F ψ p (G.sigma p)
      let d:=τ ∘ (A.chart p).symm
      (∑i:Ix3,sqSpin (actualNativeNormalizedPlusJet (A.metric p) z d y (actualPhysicalTransportNativeEPlus E Z p y) i))≤226*P ((A.chart p).symm y) := by
  intro v vs J K W P p y hy z d
  let x:=(A.chart p).symm y
  have hx:x∈(A.chart p).source:=(A.chart p).map_target hy
  have xy:A.chart p x=y:=(A.chart p).right_inv hy
  have origin (w:M):F.coframe w=ᶠ[𝓝 (A.chart w w)] fun v=>actualPhysicalOrientedSpinCoframe (G.sigma w) (A.metric w v):=mark _ _ ((A.chart w).map_source (A.memSource w))
  have spin:=actual_one_sided_original_book_controls_the_same_native_spin_frame_cost_by_its_exact_physical_bulk F R t τ ψ τs τp Ψ ts E Z sy po tr sm x x
    (A.memSource x) (G.sigma x) (G.sign x) (origin x) (G.curvature x) (G.S x) (G.fE x) (G.X x)
    (G.db x) (G.b x) (G.divE x) (G.divc x) (G.threshold x) (G.electric x) (G.rotation x) (G.mix x) (G.dbExact x) (G.divExact x)
    (G.divCurvatureZero x) (G.electricStarDiv x) (G.GaussSame x)
  have trp:=G.actual_own_pointwise_book_controls_exact_EPlus F τ ψ τs τp Ψ ts sy po tr sm origin x
  have rr:=actual_physicalTransportSquare_from_native_frame v vs E Z p x hx
    (fun i j=>congrFun (congrFun (sy p _ ((A.chart p).map_source hx)) j) i) (po p _ ((A.chart p).map_source hx))
  dsimp only at rr
  rw [xy] at rr
  apply actual_marked_native_plus_from_same_folded_physical_point F τ R ψ τs τp Ψ sm sy po p y hy (G.sigma p) (G.sign p) (mark p y hy) (curv p y hy) _ _ spin.2.2
  change sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (v ∘ (A.chart p).symm) y-v x • actualPhysicalTransportNativeEPlus E Z p y)≤150*P x
  rw [←rr]
  change 0≤actualPhysicalTransportSquare v E Z x ∧ actualPhysicalTransportSquare v E Z x≤P x ∧ _ at trp
  linarith only [trp.1,trp.2.1]

#print axioms actual_spin_the_native_paired_electric_coefficient_of_the_two_true_divergence_fields_is_smooth_in_every_spatial_chart
#print axioms actual_spin_the_same_one_sided_physical_bulk_bounds_the_true_normalized_Dirac_derivative_in_every_chart_of_the_unaltered_metric
end
end EMClassification.Tod3.SpinEnd