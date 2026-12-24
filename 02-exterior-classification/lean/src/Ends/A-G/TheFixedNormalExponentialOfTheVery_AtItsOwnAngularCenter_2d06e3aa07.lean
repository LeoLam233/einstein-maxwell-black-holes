import C30RSeatEndsTheAlreadySelectedNormalExponentialOfTheRegisteredMissingArmFixesEachWholeSignedAffineCoordinateAxisAndHasAnActualSmoothTwoSidedInverseNearItsOriginalAngularMarkR2
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge GeodesicPath ClassificationInput
noncomputable section
local notation "E" => SpaceTimeModel
/-- The base is a point of the registered completed metric, never a fictitious event of spacetime. -/
theorem the_actual_fixed_fermi_writer_of_each_named_missing_arm_preserves_the_full_original_four_dimensional_tangent_space_at_its_own_selected_center
    {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i):
    let p:=nativeArmOriginalCenter i
    HasFDerivAt D.e (ContinuousLinearMap.id ℝ E) p ∧ D.e p=p:=by
  intro p
  have p0:axisRead 0 p=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
  have p1:axisRead 1 p=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
  let b:=actualCornerFootPart;let n:=actualCornerTwoNormalPart
  have np:n p=0:=by change (axisRead 0 p) • eAxis 0+(axisRead 1 p) • eAxis 1=0;rw [p0,p1,zero_smul,zero_smul,zero_add]
  have bp:b p=p:=by change p-n p=p;rw [np,sub_zero]
  let Z:E→L[ℝ]GeodesicState:=b.prod n
  have zp:Z p=(p,0):=Prod.ext bp np
  have dE:HasFDerivAt (fun x=>D.A.exp (Z x)) (ContinuousLinearMap.id ℝ E) p:=by
    have dc:HasFDerivAt D.A.exp ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)) (Z p):=zp.symm ▸ D.A.exp_deriv_rest
    have h:=dc.comp p (show HasFDerivAt Z Z p from Z.hasFDerivAt)
    have eq:((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)).comp Z=ContinuousLinearMap.id ℝ E:=by
      ext w : 1;change (w-n w)+n w=w;exact sub_add_cancel _ _
    rw [eq] at h;exact h
  have eq:(fun x=>D.A.exp (Z x))=D.e:=funext (fun z=>(D.exactFlight z).symm)
  rw [eq] at dE
  exact ⟨dE,D.base⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_fixed_fermi_writer_of_each_named_missing_arm_preserves_the_full_original_four_dimensional_tangent_space_at_its_own_selected_center
