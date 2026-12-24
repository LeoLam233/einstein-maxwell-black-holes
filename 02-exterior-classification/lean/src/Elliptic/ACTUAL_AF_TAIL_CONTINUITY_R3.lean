import TOD4_AF_ORIGINAL_PRIMITIVE_TRACE_R3
import TOD4_GLOBAL_ACTUAL_MAGNETIC_R9
import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2

/-! Continuity of the true original AF pullback contractions. The
actual end map I is written through a genuine nearby spacetime chart;
two local differentials are composed back to dI, not compared by
near-flat estimates. The only quantitative input remains its norm. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalTailContraction_continuous
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M)
    (hJet : ∀ (p : M) (z : SpaceTimeModel), z ∈ (extChartAt STModel p).target →
      (extChartAt STModel p).symm z ∈ H.outside → MetricJetAt (coordTensor B p) z) :
    ContinuousOn (originalTailMaxwellContraction H B) {x : SpaceModel | H.R < ‖x‖} := by
  let I := H.selectedEnd.ι
  let U : Set SpaceModel := {x | H.R < ‖x‖}
  let U₀ : Set SpaceModel := {x | H.selectedEnd.R₀ < ‖x‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU₀ : IsOpen U₀ := isOpen_lt continuous_const continuous_norm
  have hOut (y : SpaceModel) (hy : y ∈ U) : I y ∈ H.outside := by
    let q : H.FarLabel := ⟨y,hy⟩
    change H.selectedEnd.ι q.val ∈ H.outside
    rw [←H.actualTailCut_val q]
    exact (H.actualTailCut q).val.property
  have dI (y : SpaceModel) (hy : y ∈ U) : ContMDiffAt CutModel STModel ∞ I y :=
    H.selectedEnd.smooth.contMDiffAt (hU₀.mem_nhds (H.beyond_original_radius.trans hy))
  intro x hx
  let p := I x
  let e := extChartAt STModel p
  let j := e ∘ I
  let A := physicalOneCoord B H.T p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hxT : j x ∈ e.target := e.map_source hp
  have hxOut : e.symm (j x) ∈ H.outside := by
    change e.symm (e (I x)) ∈ H.outside
    rw [e.left_inv hp]
    exact hOut x hx
  have dE (y : SpaceModel) (hy : I y ∈ e.source) :
      ContMDiffAt STModel (𝓘(ℝ,SpaceTimeModel)) ∞ e (I y) :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hy)
  have dj : ContDiffAt ℝ (1+1) j x := ((dE x hp).comp x (dI x hx)).contDiffAt.of_le (by simp)
  have hA : DifferentiableAt ℝ A (j x) :=
    actualPhysicalOneCoord_differentiable_localJet H B p (j x) hxT (hJet p (j x) hxT hxOut)
  have hJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    (dj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hComp : DifferentiableAt ℝ (sectionPullOne j A) x :=
    (hA.comp x (dj.differentiableAt (by decide))).clm_comp hJ
  have hEq : originalTailMaxwellContraction H B =ᶠ[𝓝 x] sectionPullOne j A := by
    filter_upwards [hU.mem_nhds hx,(dI x hx).continuousAt.eventually
      ((isOpen_extChartAt_source p).mem_nhds hp)] with y hy hyE
    have hyT : j y ∈ e.target := e.map_source hyE
    have hyInv : e.symm (j y)= I y := e.left_inv hyE
    have hySrc : I y ∈ (chartAt SpaceTimeModel p).source := by
      change (chartAt SpaceTimeModel p).source (I y)
      simpa only [e,extChartAt_source] using hyE
    have de := mdifferentiableAt_extChartAt (I:=STModel) (x:=p) hySrc
    apply ContinuousLinearMap.ext
    intro u
    have hD : fderiv ℝ j y u = chartForward p (I y) (mfderiv CutModel STModel I y u) := by
      change fderiv ℝ ((extChartAt STModel p) ∘ H.selectedEnd.ι) y u = _
      rw [←mfderiv_eq_fderiv,mfderiv_comp y de (H.tailCut_diff hy)]
      rfl
    have hBack : mfderiv STModel STModel e.symm (j y)
        (chartForward p (I y) (mfderiv CutModel STModel I y u)) =
        mfderiv CutModel STModel I y u :=
      physicalTangent_chart_right_inverse_at_source p (I y) hyE (mfderiv CutModel STModel I y u)
    rw [sectionPullOne,ContinuousLinearMap.comp_apply,hD]
    change B (I y) (H.T (I y)) (mfderiv CutModel STModel I y u) =
      B (e.symm (j y)) (H.T (e.symm (j y)))
        (mfderiv STModel STModel e.symm (j y) (chartForward p (I y) (mfderiv CutModel STModel I y u)))
    rw [hBack,hyInv]
  exact (hComp.congr_of_eventuallyEq hEq).continuousAt.continuousWithinAt

theorem actualOriginalTailBothContractions_continuous
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside) :
    ContinuousOn (originalTailMaxwellContraction H H.F) {x : SpaceModel | H.R < ‖x‖} ∧
    ContinuousOn (originalTailMaxwellContraction H (actualOrientedDual o H.g H.F))
      {x : SpaceModel | H.R < ‖x‖} := by
  constructor
  · exact actualOriginalTailContraction_continuous H H.F
      (fun p z hz _ => actualMetricJetAt H.F H.F_smooth p z hz)
  · exact actualOriginalTailContraction_continuous H (actualOrientedDual o H.g H.F)
      (fun p z hz hD => actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F
        H.g_smooth H.F_smooth H.lorentz p z hz hD)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalTailContraction_continuous
#print axioms EMClassification.Tod4.actualOriginalTailBothContractions_continuous