import TOD4_RAYCHAUDHURI_CHART_TRACE_R3
import TOD2_NORM_KILLING_COMM_R4

/-! The nonintegrable-normal Raychaudhuri identity for the same
physical chart connection. No condition of hypersurface orthogonality
is imposed: the full square of ∇n is retained for the Ω correction. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators ContDiff
noncomputable section

abbrev RayE := SpaceTimeModel

def actualNablaTwoAtDirection (G : Cov2) (V : RayE → RayE) (x u : RayE) : RayE →L[ℝ] RayE :=
  let A := chartCovariantVectorSlot G V x
  let C := chartGamma G x u
  fderiv ℝ (chartCovariantVectorSlot G V) x u + C.comp A - A.comp C

theorem actualNablaTwoAtDirection_reads (G : Cov2) (V : RayE → RayE) (x u v : RayE)
    (hA : DifferentiableAt ℝ (chartCovariantVectorSlot G V) x) :
    actualNablaTwoAtDirection G V x u v = normChartNablaTwo G V x u v := by
  let A := chartCovariantVectorSlot G V
  have h := (ContinuousLinearMap.apply ℝ RayE v).hasFDerivAt.comp x hA.hasFDerivAt
  have hD : fderiv ℝ (fun y => normChartNabla G V y v) x u =
      fderiv ℝ A x u v :=
    congrArg (fun D : RayE →L[ℝ] RayE => D u) h.fderiv
  unfold actualNablaTwoAtDirection normChartNablaTwo
  simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply]
  change _ =
    fderiv ℝ (fun y => normChartNabla G V y v) x u +
      chartGamma G x u (A x v) - A x (chartGamma G x u v)
  rw [hD]

theorem actualNablaTwo_trace (G : Cov2) (V : RayE → RayE) (x u : RayE) :
    chartCLMTrace (actualNablaTwoAtDirection G V x u) =
      chartCLMTrace (fderiv ℝ (chartCovariantVectorSlot G V) x u) := by
  unfold actualNablaTwoAtDirection
  dsimp only
  rw [map_sub,map_add,chartCLMTrace_comp_comm (chartGamma G x u) (chartCovariantVectorSlot G V x)]
  abel

theorem actualNabla_acceleration_variable_slot
    (G : Cov2) (V : RayE → RayE) (x u : RayE)
    (hV : DifferentiableAt ℝ V x)
    (hA : DifferentiableAt ℝ (chartCovariantVectorSlot G V) x) :
    let A := chartCovariantVectorSlot G V
    let acc := fun y => A y (V y)
    chartCovariantVectorSlot G acc x u =
      normChartNablaTwo G V x u (V x) + A x (A x u) := by
  let A := chartCovariantVectorSlot G V
  let acc := fun y => A y (V y)
  have hD : fderiv ℝ acc x u =
      fderiv ℝ A x u (V x) + A x (fderiv ℝ V x u) := by
    have hd := congrArg (fun D : RayE →L[ℝ] RayE => D u)
      (hA.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv
    simpa only [acc,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.flip_apply,add_comm] using hd
  change chartCovariantVectorSlot G acc x u =
      normChartNablaTwo G V x u (V x)+A x (A x u)
  rw [←actualNablaTwoAtDirection_reads G V x u (V x) hA,chartCovariantVectorSlot_apply,hD]
  dsimp only [actualNablaTwoAtDirection]
  simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply]
  rw [show A x u=fderiv ℝ V x u+chartGamma G x u (V x) from rfl,map_add]
  abel

theorem actualRaychaudhuri_same_connection
    (G : Cov2) (V : RayE → RayE) (x : RayE)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hV : ContDiffAt ℝ (1+1) V x)
    (hVgerm : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y) :
    let A := chartCovariantVectorSlot G V
    let acc := fun y => A y (V y)
    chartVectorDivergence G acc x =
      fderiv ℝ (chartVectorDivergence G V) x (V x)+chartCLMTrace ((A x).comp (A x))+
        (∑ i : Ix4,∑ j : Ix4,ricci G x i j*V x i*V x j) := by
  let A := chartCovariantVectorSlot G V
  let acc := fun y => A y (V y)
  have hA : DifferentiableAt ℝ A x := chartCovariantVectorSlot_differentiable G V x M near hV
  have dV : DifferentiableAt ℝ V x := hV.differentiableAt (by decide)
  have hacc : DifferentiableAt ℝ acc x := hA.clm_apply dV
  have hD (i : Ix4) :
      chartCovariantVectorSlot G acc x (eAxis i) i =
        normChartNablaTwo G V x (V x) (eAxis i) i +
        normChartCurvature G x (eAxis i) (V x) (V x) i +
        ((A x).comp (A x)) (eAxis i) i := by
    have h1 := actualNabla_acceleration_variable_slot G V x (eAxis i) dV hA
    have h2 := congrArg (fun w : RayE => w i) (norm_actual_ricci_commutator M hV (eAxis i) (V x))
    change chartCovariantVectorSlot G acc x (eAxis i) = _ at h1
    have h3 := congrArg (fun w : RayE => w i) h1
    change chartCovariantVectorSlot G acc x (eAxis i) i =
      normChartNablaTwo G V x (eAxis i) (V x) i + ((A x).comp (A x)) (eAxis i) i at h3
    change
      normChartNablaTwo G V x (eAxis i) (V x) i - normChartNablaTwo G V x (V x) (eAxis i) i =
      normChartCurvature G x (eAxis i) (V x) (V x) i at h2
    linarith only [h2,h3]
  have hH : (∑ i : Ix4,normChartNablaTwo G V x (V x) (eAxis i) i) =
      fderiv ℝ (chartVectorDivergence G V) x (V x) := by
    rw [chartVectorDivergence_derivative_trace G V x (V x) hA hVgerm,
      ←actualNablaTwo_trace G V x (V x),chartCLMTrace_slots]
    exact Finset.sum_congr rfl (fun i _ =>
      congrArg (fun w : RayE => w i) (actualNablaTwoAtDirection_reads G V x (V x) (eAxis i) hA).symm)
  have hR : (∑ i : Ix4,normChartCurvature G x (eAxis i) (V x) (V x) i) =
      ∑ i : Ix4,∑ j : Ix4,ricci G x i j*V x i*V x j :=
    norm_full_actual_axis_curvature_trace G x (V x) (V x) M near
  change chartVectorDivergence G acc x = _
  rw [chartVectorDivergence_isTrace G acc x hacc,←chartCLMTrace_matrix,chartCLMTrace_slots]
  simp only [hD,Finset.sum_add_distrib,hR,hH]
  rw [chartCLMTrace_slots]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNablaTwoAtDirection_reads
#print axioms EMClassification.Tod4.actualNablaTwo_trace
#print axioms EMClassification.Tod4.actualNabla_acceleration_variable_slot
#print axioms EMClassification.Tod4.actualRaychaudhuri_same_connection