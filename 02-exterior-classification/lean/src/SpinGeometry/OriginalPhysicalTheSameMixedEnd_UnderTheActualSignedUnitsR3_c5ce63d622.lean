import C30RSeatSpin.OriginalPhysicalTheSameMeasuredSignedChamberReadsItsTwoActualGaussTensorsAndPhysicalUnitNormal
import C30RTod6SamePhysicalFiniteFaceFourMixedForms

/-! The genuine mixed writer already has the same smooth Maxwell and Komar
fields throughout its signed intersection. Retain vector parity and all four
zero mixed rows at every fixed angular foot, not only the named origin. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ
local notation "Rr" => actualFaceReflectLinear
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem c30rTod2_the_same_original_mixed_positive_writer_has_its_even_true_stationary_vector_and_all_original_mixed_rows_at_every_fixed_angular_foot
    (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×C→M)(κ η T a d:ℝ)(ep:0<η)(gt:1<a)(dp:0<d)
    (Φ:ℝ×C→C)(fc:Continuous Φ)(id₀:∀y,Φ (0,y)=y)
    (act:∀q∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2)∈truePositiveNormalSquare η→∀y,
      Y ((Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2),Φ (s,y))=H.flow.eval s (Y (q,y)))
    (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i)
    (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,
      H.flow.eval T (Y (q,y))=Y ((a*q.1,q.2/a),y)):
    let P:=fun w:ℝ×Ω=>A.θ (Φ (w.1,A.θ.symm w.2))
    let V:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
    let p:=c30rTod5LiftArmScreen (A.θ i)
    let g:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
    let F:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
    ∃O:Opens E,p∈O ∧ (O:Set E)⊆A.O ∧
      actualGraphFaceMetricPull g=g ∧ actualGraphFaceMetricPull F=F ∧
      (∀z∈O,Rr (V z)=V (Rr z)) ∧
      (∀z∈O,Rr z=z→c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g V) z) ∧
      (∀z∈O,(g z).det<0) ∧
      (∀k l,ContDiffOn ℝ ∞ (fun z=>g z k l) O ∧ ContDiffOn ℝ ∞ (fun z=>F z k l) O) ∧
      ContDiffOn ℝ ∞ V O ∧
      ∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ A.X z ∧ A.X z∈H.outside ∧
        g z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧
        F z=restMassActualNativeSpacetimeTensorPull A.X H.F z ∧ mfderiv STModel STModel A.X z (V z)=H.T (A.X z) ∧
        writtenKillingTwo g V z=restMassActualNativeSpacetimeTensorPull A.X (actualExteriorOne (fun q=>H.g q (H.T q))) z:=by
  classical
  intro P V p g F
  obtain ⟨U,pu,au,_,sm,_,inv,lor,_,pos,_⟩:=
    the_original_physical_corner_admits_a_single_signed_lorentzian_electromagnetic_room_with_the_literal_metric_and_alternating_two_form_on_its_own_exterior_and_true_reflected_side H Y κ T a d gt dp i A ret
  obtain ⟨B,bo,pb,_,st,vs,gen⟩:=
    the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep Φ fc id₀ act i A
  let O:Opens E:=U ⊓ ⟨B,bo⟩
  have po:p∈O:=⟨pu,pb⟩
  have lu:(O:Set E)⊆U:=fun _ hz=>hz.1
  have rb:(O:Set E)⊆B:=fun _ hz=>hz.2
  have gs(k l:Ix4):ContDiffOn ℝ ∞ (fun z=>g z k l) O:=(sm k l).1.mono lu
  have vsm:ContDiffOn ℝ ∞ V O:=vs.mono rb
  have orient(z:E)(hz:z∈O):Rr (V z)=V (Rr z):=
    c30rTod6_the_original_stationary_generator_is_even_as_a_vector_on_the_true_signed_mixed_room κ P z (st z (rb hz))
  have four(q:E)(qo:q∈O)(qfix:Rr q=q):c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g V) q:=by
    have kp:=c30rTod6_the_genuine_Komar_two_form_has_no_mixed_slots_at_the_virtual_or_actual_center
      g V O O.isOpen q qo qfix inv.1 (fun z hz=>orient z hz) gs vsm
    exact c30rTod6_all_four_measured_forms_kill_the_two_normal_directions_against_every_angular_tangent
      g F (writtenKillingTwo g V) q (lor q (lu qo)).1
      (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis g q qfix inv.1)
      (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis F q qfix inv.2) kp
  let U₀:Set E:=(O:Set E)∩{z|0<z 0 ∧ 0<z 1}
  have uo:IsOpen U₀:=O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  have uU:U₀⊆O:=fun _ hz=>hz.1
  have Xsm(z:E)(hz:z∈O)(h0:0<z 0)(h1:0<z 1):ContMDiffAt STModel STModel ∞ A.X z:=
    (A.positive_room z (au (lu hz)) h0 h1).1.1
  have js:ContMDiffOn STModel STModel ∞ A.X U₀:=fun z hz=>(Xsm z hz.1 hz.2.1 hz.2.2).contMDiffWithinAt
  have phys:=the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point H A.X U₀ uo js g V
    (fun k l=>(gs k l).mono uU) (vsm.mono uU)
    (fun z hz=>(pos z (lu hz.1) hz.2.1 hz.2.2).2.2.1) (fun z hz=>gen z (rb hz.1) hz.2.1 hz.2.2)
  refine ⟨O,po,lu.trans au,inv.1,inv.2,orient,four,fun z hz=>(lor z (lu hz)).1,
    fun k l=>⟨gs k l,(sm k l).2.mono lu⟩,vsm,?_⟩
  intro z hz h0 h1
  obtain ⟨out,_,met,em⟩:=pos z (lu hz) h0 h1
  exact ⟨Xsm z hz h0 h1,out,met,em,gen z (rb hz) h0 h1,phys ⟨hz,h0,h1⟩⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod2_the_same_original_mixed_positive_writer_has_its_even_true_stationary_vector_and_all_original_mixed_rows_at_every_fixed_angular_foot


/-! The genuine old stationary vector keeps its sign and all four
components under the very same linear change from normal null units to
regular signed units. No second stationary field is chosen. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Topology Tod4 ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "R" => actualFaceReflectLinear

theorem c30rTod2_the_same_original_signed_vector_transports_its_parity_and_exact_original_push_through_its_true_linear_normal_units
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))
    (L:E≃L[ℝ]E)(commute:∀z:E,L (R z)=R (L z))
    (X:E→M)(V:E→E)(O:Set E)(P:Set E)(le:P⊆O)
    (Vs:ContDiffOn ℝ ∞ V O)(turn:∀z∈O,R (V z)=V (R z))
    (Xs:∀z∈P,ContMDiffAt STModel STModel ∞ X z)
    (phys:∀z∈P,mfderiv STModel STModel X z (V z)=H.T (X z)):
    let U : Set E := (L : E → E) ⁻¹' O;
    let W : E → E := fun z => L.symm (V (L z));
    let F : E → M := X ∘ (L : E → E);
    ContDiffOn ℝ ∞ W U ∧
    (∀z∈U,W (R z)=R (W z)) ∧
    (∀ z : E, L z ∈ P → ContMDiffAt STModel STModel ∞ F z ∧
      mfderiv STModel STModel F z (W z)=H.T (F z)):=by
  intro U W F
  have ls:ContDiffOn ℝ ∞ (L:E→E) U:=L.contDiff.contDiffOn
  have vw:ContDiffOn ℝ ∞ (V ∘ (L : E → E)) U:=Vs.comp ls (fun _ hz=>hz)
  have ws:ContDiffOn ℝ ∞ W U:=L.symm.contDiff.comp_contDiffOn vw
  refine ⟨ws,?_,?_⟩
  · intro z hz
    apply L.injective
    change L (L.symm (V (L (R z))))=L (R (L.symm (V (L z))))
    rw [L.apply_symm_apply,commute z,commute (L.symm (V (L z))),L.apply_symm_apply]
    exact (turn (L z) hz).symm
  · intro z hz
    have ls':ContMDiffAt STModel STModel ∞ (L:E→E) z:=
      contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt
    have xs':ContMDiffAt STModel STModel ∞ X (L z):=Xs (L z) hz
    have sm:ContMDiffAt STModel STModel ∞ F z:=xs'.comp z ls'
    have ld:HasMFDerivAt STModel STModel (L:E→E) z L.toContinuousLinearMap:=
      L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    have xd:HasMFDerivAt STModel STModel X (L z) (mfderiv STModel STModel X (L z)):=
      (xs'.mdifferentiableAt (by simp)).hasMFDerivAt
    have df:mfderiv STModel STModel F z=(mfderiv STModel STModel X (L z)).comp L.toContinuousLinearMap:=
      (xd.comp z ld).mfderiv
    refine ⟨sm,?_⟩
    rw [df]
    change mfderiv STModel STModel X (L z) (L (L.symm (V (L z))))=H.T (X (L z))
    rw [L.apply_symm_apply]
    exact phys (L z) hz

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_original_signed_vector_transports_its_parity_and_exact_original_push_through_its_true_linear_normal_units
