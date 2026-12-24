import C30RSeatEndsBothOriginalFieldsOnAMovingCompletedArmAgreeUpToTheClosedCornerByTheirTruePositiveWedgeWithoutAnyOriginalSpacetimePointAtAnOmittedOriginR4
import C30RSeatEndsTheTrueSimultaneousNormalExponentialOfOneCompletedEndRespectsItsTwoActualFacesAtAllAspectRatiosAndIsTheOriginalFlightWhereTheCornerIsAttainedR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput Tod3.RestHarmonic Tod4
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]

private theorem actualWrittenNormalLine(K:E→E)(z:E)(d:DifferentiableAt ℝ K (actualCornerFootPart z))
    (line:∀t:ℝ,K (actualCornerFootPart z+t • actualCornerTwoNormalPart z)=
       actualCornerFootPart (K z)+t • actualCornerTwoNormalPart (K z)):
    stateMap K (actualCornerFootPart z,actualCornerTwoNormalPart z)=
      (actualCornerFootPart (K z),actualCornerTwoNormalPart (K z)):=by
  let x:=actualCornerFootPart z;let v:=actualCornerTwoNormalPart z
  let y:=actualCornerFootPart (K z);let w:=actualCornerTwoNormalPart (K z)
  let g:=fun t:ℝ=>x+t • v;let l:=fun t:ℝ=>y+t • w
  have start:g 0=x:=by simp [g]
  have d0:HasDerivAt g v 0:=by
    simpa [g] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have d1:HasDerivAt l w 0:=by
    simpa [l] using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add y)
  have eq:K∘g=l:=funext line
  have atX:HasFDerivAt K (fderiv ℝ K x) x:=d.hasFDerivAt
  have kd:HasDerivAt (K∘g) (fderiv ℝ K x v) 0:=atX.comp_hasDerivAt_of_eq 0 d0 start.symm
  rw [eq] at kd
  apply Prod.ext
  · change K (actualCornerFootPart z)=actualCornerFootPart (K z)
    simpa only [zero_smul,add_zero] using line 0
  · exact kd.unique d1

/-- For the actual chart change of one global Gaussian arm, relabelling the
same angle and applying the stationary advance transports the *two normal*
initial conditions together, including at nonmaterial origins. -/
theorem the_two_normal_initial_data_of_the_actual_completed_Gaussian_arm_have_the_literal_same_state_after_the_original_angular_chart_change
    (κ s:ℝ)(P:ℝ→C→C)(x y:C)(z:E)
    (reg:DifferentiableAt ℝ (originalGaussianMovingArmChange κ s P x y) (actualCornerFootPart z)):
    let K:=originalGaussianMovingArmChange κ s P x y
    stateMap K (actualCornerFootPart z,actualCornerTwoNormalPart z)=
      (actualCornerFootPart (K z),actualCornerTwoNormalPart (K z)):=by
  intro K
  apply actualWrittenNormalLine K z reg
  intro t
  change originalGaussianMovingArmChange κ s P x y (actualCornerFootPart z+t • actualCornerTwoNormalPart z)=_
  ext i;fin_cases i <;> simp [K,originalGaussianMovingArmChange,actualCornerFootPart,actualCornerTwoNormalPart,axisRead,eAxis] <;> ring

/-- The extension metric outside the quadrant, or absence of an original
spacetime point at its vertex, does not affect this compatibility. Only
physical fields of the SAME positive arm and its original time map are used
on the open overlap; the conclusion is equality of the (generally nonlinear)
joint normal exponential flights, not only of their first derivatives. -/
theorem simultaneous_normal_flights_in_two_completed_rooms_of_one_physical_arm_differ_only_by_the_actual_angular_stationary_relabelling
    {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))(κ s t:ℝ)(P:ℝ→C→C)(x y:C)(old new:E→M)
    (G F G' F':Cov2)(O V:Set E)(oo:IsOpen O)(vo:IsOpen V)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) O)
    (gs':∀i j,ContDiffOn ℝ ∞ (fun z=>G' z i j) V ∧ ContDiffOn ℝ ∞ (fun z=>F' z i j) V)
    (det:∀z∈O,(G z).det<0)(det':∀z∈V,(G' z).det<0)
    (sym:∀z i j,G z i j=G z j i)(sym':∀z i j,G' z i j=G' z j i):
    let φ:=originalGaussianMovingArmChange κ s P x y
    MapsTo φ O V→ContDiffOn ℝ ∞ φ O→
    (∀z∈O,0<z 0→0<z 1→PhysicalRegularAt old (φ z) ∧ PhysicalRegularAt new z)→
    (∀z∈O,0<z 0→0<z 1→ old (φ z)=H.flow.eval t (new z))→
    (∀z∈O,0<z 0→0<z 1→G' (φ z)=restMassActualNativeSpacetimeTensorPull old H.g (φ z) ∧
        F' (φ z)=restMassActualNativeSpacetimeTensorPull old H.F (φ z) ∧
        G z=restMassActualNativeSpacetimeTensorPull new H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull new H.F z)→
    ∀(p q:E)(A:ActualChartIVP G O p)(B:ActualChartIVP G' V q)(z:E),
      let u:GeodesicState:=(actualCornerFootPart z,actualCornerTwoNormalPart z)
      let w:GeodesicState:=(actualCornerFootPart (φ z),actualCornerTwoNormalPart (φ z))
      u.1∈O→u∈A.domain→w∈B.domain→
      (∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈O ∧ 0<(A.unitArc u t).1 0 ∧ 0<(A.unitArc u t).1 1)→
        φ (A.exp u)=B.exp w:=by
  intro φ maps sm reg adv raw p q A B z u w base src dst arc
  let Q:=O∩{k:E|0<k 0 ∧ 0<k 1}
  have qo:IsOpen Q:=oo.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  have sd(z:E)(hz:z∈O):ContDiffAt ℝ ∞ φ z:=sm.contDiffAt (oo.mem_nhds hz)
  have eq:stateMap φ u=w:=the_two_normal_initial_data_of_the_actual_completed_Gaussian_arm_have_the_literal_same_state_after_the_original_angular_chart_change κ s P x y z ((sd _ base).differentiableAt (by decide))
  have iso(k:E)(hk:k∈Q)(v w:E):immersionMetric G' φ k v w=chartB G k v w:=by
    have h:=the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M H t O oo old new φ G' F' G F reg adv raw sd k hk.1 hk.2.1.le hk.2.2.le
      (fun i j=>⟨((gs' i j).1.contDiffAt (vo.mem_nhds (maps hk.1))).continuousAt,((gs' i j).2.contDiffAt (vo.mem_nhds (maps hk.1))).continuousAt⟩)
      (fun i j=>⟨((gs i j).1.contDiffAt (oo.mem_nhds hk.1)).continuousAt,((gs i j).2.contDiffAt (oo.mem_nhds hk.1)).continuousAt⟩)
    exact (h v w).1
  exact (two_actual_completed_corner_rooms_intertwine_their_entire_joint_normal_exponentials_from_only_the_open_wedge_isometry G G' O V Q oo vo qo inter_subset_left φ maps sm (fun i j=>(gs i j).1) det sym (fun i j=>(gs' i j).1) det' sym' iso A B u src (eq.symm ▸ dst) arc).trans (congrArg B.exp eq)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.simultaneous_normal_flights_in_two_completed_rooms_of_one_physical_arm_differ_only_by_the_actual_angular_stationary_relabelling
