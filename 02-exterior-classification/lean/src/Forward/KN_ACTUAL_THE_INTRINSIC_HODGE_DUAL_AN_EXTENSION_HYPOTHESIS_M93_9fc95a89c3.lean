import integration_tod3.StationaryActualBoxOriginalEquations
import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


omit [IsManifold STModel ∞ M] in
theorem kn_actual_the_written_components_of_a_physical_tensor_in_a_chart_depend_only_on_its_own_value_at_the_same_event
    (G B:MetricField M) (p:M) (z:E) (h:G ((extChartAt STModel p).symm z)=B ((extChartAt STModel p).symm z)):
    coordTensor G p z=coordTensor B p z:=by
  ext i j
  let e:=extChartAt STModel p
  let v:Ix4→TVec (e.symm z):=fun k=>mfderiv STModel STModel e.symm z (eAxis k)
  exact congrArg (fun B:TVec (e.symm z)→L[ℝ]TVec (e.symm z)→L[ℝ]ℝ=>B (v i) (v j)) h

omit [IsManifold STModel ∞ M] in
theorem kn_actual_the_physical_oriented_Hodge_star_of_two_fields_uses_only_their_values_at_the_same_unrestricted_tangent_space
    {D:Set M} (o:ActualOrientationOn D) (G G' B B':MetricField M) (p:M) (g:G p=G' p) (b:B p=B' p):
    actualOrientedDual o G B p=actualOrientedDual o G' B' p:=by
  let e:=extChartAt STModel p
  have eg:e.symm (e p)=p:=e.left_inv (mem_extChartAt_source p)
  have gm:=kn_actual_the_written_components_of_a_physical_tensor_in_a_chart_depend_only_on_its_own_value_at_the_same_event G G' p (e p) (eg.symm ▸ g)
  have bm:=kn_actual_the_written_components_of_a_physical_tensor_in_a_chart_depend_only_on_its_own_value_at_the_same_event B B' p (e p) (eg.symm ▸ b)
  let V:TVec p→L[ℝ]E:=mfderiv STModel STModel e p
  let pack:=fun B:FourMatrix=>∑i:Ix4,∑j:Ix4,B i j • ((axisRead i).comp V).smulRight ((axisRead j).comp V)
  exact congrArg pack (congrArg₂ (fun G B:FourMatrix=>physicalPointDual G B (o.sign p (e p))) gm bm)

theorem kn_actual_one_genuine_spacetime_box_has_the_physical_Hodge_of_any_metric_with_signature_only_on_the_original_exterior_without_a_global_metric_extension_input
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (P:ActualAffinePhysicalBox H p)
    (o:ActualOrientationOn H.outside) (mark:∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det)
    (G B:MetricField M)
    (lor:∀x∈H.outside,∃A:TVec x≃L[ℝ]E,∀u v,G x u v= -(A u 0*A v 0)+∑i:Fin 3,A u i.succ*A v i.succ)
    (y:E) (hy:y∈P.dom):
    hodgeTwo (P.pullOriginal G) (P.pullOriginal B) y=P.pullOriginal (actualOrientedDual o G B) y:=by
  classical
  let G':MetricField M:=fun x=>if x∈H.outside then G x else H.g x
  have live(x:M) (hx:x∈H.outside):G' x=G x:=by simp [G',hx]
  have big:LorentzSignature G':=by
    intro x
    by_cases hx:x∈H.outside
    · simpa only [live x hx] using lor x hx
    · simpa [G',hx] using H.lorentz x
  let z:=P.coordinates y
  let e:=extChartAt STModel p.val
  obtain ⟨zt,hd⟩:=P.chart_original_domain hy
  have gm:=kn_actual_the_written_components_of_a_physical_tensor_in_a_chart_depend_only_on_its_own_value_at_the_same_event G' G p.val z (live (e.symm z) hd)
  have sm:=kn_actual_the_physical_oriented_Hodge_star_of_two_fields_uses_only_their_values_at_the_same_unrestricted_tangent_space o G' G B B (e.symm z) (live _ hd) rfl
  have fm:=kn_actual_the_written_components_of_a_physical_tensor_in_a_chart_depend_only_on_its_own_value_at_the_same_event (actualOrientedDual o G' B) (actualOrientedDual o G B) p.val z sm
  have det:(coordTensor G p.val z).det<0:=by
    rw [←gm];exact actualWritten_lorentz_det_negative G' big p.val zt
  have starRow(i j:Ix4):coordTensor (actualOrientedDual o G B) p.val z i j=o.sign p.val z*hodgeTwo (coordTensor G p.val) (coordTensor B p.val) z i j:=by
    rw [←fm,←physicalPointDual_eq_coord]
    have s:=actualOrientedDual_chart_receipt o G' B big p.val z zt hd i j
    rw [←physicalPointDual_eq_coord,gm] at s
    exact s
  ext i j
  exact actual_coordinate_hodge_pull_signed (coordTensor G p.val) (coordTensor B p.val)
    (coordTensor (actualOrientedDual o G B) p.val) P.coordinates y (o.sign p.val z)
    (o.sign_unit p.val z zt hd) det (mark y hy) starRow i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_genuine_spacetime_box_has_the_physical_Hodge_of_any_metric_with_signature_only_on_the_original_exterior_without_a_global_metric_extension_input
