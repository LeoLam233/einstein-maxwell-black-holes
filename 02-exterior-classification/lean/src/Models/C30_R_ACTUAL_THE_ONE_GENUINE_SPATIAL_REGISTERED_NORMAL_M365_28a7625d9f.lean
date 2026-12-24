import TOD2_C30R_ACTUAL_THE_ONE_TRUE_SECTION_IN_ITS_GENUINE_ADM_CHART_HAS_THE_ACTUAL_RECHARTED_METRIC_MIXED_FORM_AND_ALL_THREE_FAR_SHIFT_BOUNDS_FROM_THE_ONE_ORIGINAL_DIRAC_BUDGET_M298
import integration_tod3.RecoveryActualThetaPrimitiveAfterSameCurvatureZero

/-! The Cartesian shell metric and mixed stationary readings are evaluations of the actual transformed Lorentz metric on the genuine section differential.  In particular the conformally rescaled developed X, not an independently prescribed shift, is what is paired against an arbitrary Cartesian tangent. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SpatialChartCovariance
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9400000
variable {B M:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

local notation "E" => SpaceTimeModel

theorem kn_actual_the_native_cartesian_section_of_the_genuine_mass_shell_reads_the_same_unscaled_physical_three_metric_and_Killing_shift_on_every_actual_space_tangent_not_only_in_the_chosen_orthogonal_frame
    (C:ActualSpatialMetricAtlas B) (κ:B→M) (g:MetricField M) (T:(w:M)→TVec w)
    (e:OpenPartialHomeomorph B SpaceModel) (y:SpaceModel) (hy:y∈e.target)
    (ss:ContMDiff CutModel STModel ∞ κ) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (ac:∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q)
    (ai:∀q,ContMDiffAt NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q q))
    (met:∀q z,C.metric q z=restMassActualNativeSpatialSectionPull (κ∘(C.chart q).symm) g z)
    (u:B→ℝ) (μ ρ:ℝ) (rp:0<ρ) (rad:ρ=μ*Real.exp (u (e.symm y))):
    let q:=e.symm y
    let a:=C.chart q
    let z:=a q
    let h:=C.metric q z
    let J:=SpatialChartCovariance.actualChartJacobian (a∘e.symm) y
    let η:=fun w=>g w (T w)
    let ξ:=knActualNativeMapOneform (κ∘a.symm) η z
    let s:=κ∘e.symm
    let L:SpaceModel→L[ℝ]E:=mfderiv NativeSpaceModel STModel s y
    let X:=knActualDevelopedOriginalSpatialShift s g T (u∘e.symm) y
    (∀i k,h i k=h k i) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    sq3 ((actualSpinFrame h).transpose *ᵥ ξ)≤1 →
    J.transpose*h*J=(μ^2/ρ^2) • (1:SpinRealMatrix) →
    (∀v w:SpaceModel,g (s y) (L v) (L w)=(μ^2/ρ^2)*inner ℝ v w) ∧
      ∀v:SpaceModel,g (s y) (T (s y)) (L v)=(μ^2/ρ^2)*inner ℝ X v:=by
  intro q a z h J η ξ s L X sy pos cost registered
  let scale:=μ^2/ρ^2
  have read:restMassActualNativeSpatialSectionPull s g y=scale • (1:SpinRealMatrix):=
    (kn_actual_both_original_spatial_Gram_and_mixed_Killing_row_of_the_same_section_pull_to_the_present_marked_end_chart_and_its_true_Dirac_rotation_budget_bounds_all_three_actual_columns C κ g T e y hy ss ei ac ai met sy pos cost).1.trans registered
  let G:ChartBilinear:=g (s y)
  let Is:SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ:=innerSL ℝ
  have extend (F B:SpaceModel→L[ℝ]ℝ) (basis:∀i:Ix3,F (endUnitAxis i)=B (endUnitAxis i)) (v:SpaceModel):F v=B v:=by
    calc F v=F (∑i:Ix3,v i • endUnitAxis i):=congrArg F (sum_smul_endUnitAxis v).symm
         _=B (∑i:Ix3,v i • endUnitAxis i):=by simp only [map_sum,map_smul,basis]
         _=B v:=congrArg B (sum_smul_endUnitAxis v)
  have axial(i j:Ix3):G (L (endUnitAxis i)) (L (endUnitAxis j))=scale*Is (endUnitAxis i) (endUnitAxis j):=by
    have row:=congrArg (fun m:SpinRealMatrix=>m i j) read
    change G (L (endUnitAxis i)) (L (endUnitAxis j))=scale*((1:SpinRealMatrix) i j) at row
    change G (L (endUnitAxis i)) (L (endUnitAxis j))=scale*inner ℝ (endUnitAxis i) (endUnitAxis j)
    rw [row,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
    fin_cases i <;> fin_cases j <;> norm_num [endUnitAxis,dot3,Matrix.one_apply]
  have first(i:Ix3)(w:SpaceModel):G (L (endUnitAxis i)) (L w)=scale*Is (endUnitAxis i) w:=
    extend ((G (L (endUnitAxis i))).comp L) (scale • Is (endUnitAxis i)) (axial i) w
  refine ⟨fun v w=>extend ((G.flip (L w)).comp L) (scale • Is.flip w) (fun i=>first i w) v,?_⟩
  let F:SpaceModel→L[ℝ]ℝ:=(g (s y) (T (s y))).comp L
  have inj:scale*Real.exp (2*(u (e.symm y)))=1:=by
    rw [two_mul,Real.exp_add]
    change μ^2/ρ^2*(Real.exp (u (e.symm y))*Real.exp (u (e.symm y)))=1
    field_simp [rp.ne'] <;> rw [rad] <;> ring
  have readX(i:Ix3):scale*(X i)=F (endUnitAxis i):=by
    change scale*(Real.exp (2*u (e.symm y))*F (endUnitAxis i))=_
    rw [←mul_assoc,inj,one_mul]
  intro v
  have vv:F v=∑i:Ix3,v i*F (endUnitAxis i):=by
    calc
      _=F (∑i:Ix3,v i • endUnitAxis i):=congrArg F (sum_smul_endUnitAxis v).symm
      _=_:=by rw [map_sum];simp only [map_smul,smul_eq_mul]
  change F v=scale*inner ℝ X v
  rw [vv,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot,Fin.sum_univ_three]
  simp only [←readX,dot3]
  ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_cartesian_section_of_the_genuine_mass_shell_reads_the_same_unscaled_physical_three_metric_and_Killing_shift_on_every_actual_space_tangent_not_only_in_the_chosen_orthogonal_frame
