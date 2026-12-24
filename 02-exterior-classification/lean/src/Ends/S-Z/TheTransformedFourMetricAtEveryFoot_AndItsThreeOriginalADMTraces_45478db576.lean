import C30RSeatEndsTheFullTransformedCornerOfAnyGenuineMixedReferenceUsesItsActualThreePhysicalPotentialTracesAndItsExactAngularTimeVelocityOnTheSameMaterialRoomR4
import C30RSeatEndsTheEntireCanonicalSharpCornerTensorInEveryActualMixedReceivingRoomIsTransportedByTheFullNormalAndAngularJacobianFromTheRoomOfItsSharedPhysicalMarkR6
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem formFromRealAxes (A B:E→L[ℝ]E→L[ℝ]ℝ)
 (eq:∀i j:Ix4,A (eAxis i) (eAxis j)=B (eAxis i) (eAxis j)):∀u v,A u v=B u v:=by
  intro u v
  conv_lhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  conv_rhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,eq]

/-- Each point of a real angle room is a centre of another real physical
receiving room. The true full four-dimensional rechart, not an angular
coordinate identification in isolation, transfers the sharp normal form
to every such point; the virtual corner never enters spacetime. -/
theorem the_entire_true_parameter_dependent_mixed_tensor_at_every_label_of_any_registered_signed_room_is_computed_from_the_same_original_three_potentials_and_physical_angle_at_that_label
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Q.a)(qb:adm.magnetic=Q.b)(qψ:adm.twist=Q.ψ)
 (G:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
     G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (G (p,y)))
 (A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)(R:∀i,OriginalCountedSignedSharpRindlerRoom Q adm (A i))
 (U:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i))(tr:C→ℝ×ℝ×ℝ)
 (trueRead:∀i,∀y∈(U i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y);tr y=((U i).E₀ q,(U i).B₀ q,(U i).Ψ₀ q))
 (i y:C)(iy:y∈(R i).near)(df:DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y))(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
 let x:=c30rTod5LiftArmScreen ((A y).θ y)
 let p:=c30rTod5LiftArmScreen ((A i).θ y)
 let γ:=chartB (A y).g x
 let Y:=c30rTod5LiftArmScreen (deriv (fun t:ℝ=>(A y).θ (F (t,y))) 0)
 let D:=fderiv ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y)
 let J:=actualMixedBothNormalAngularColumn D
 let l:=actualAngularCapJitter s
 let q:=γ Y Y
 let L:=actualAngularCapCanonicalFactor s q (tr y).1 (tr y).2.1 (tr y).2.2
 ∀u v:E,chartB ((R i).g s) p u v=L*(γ (J u) (J v)-l*(2+l*q)/(1+l*q)^2*γ Y (J u)*γ Y (J v)):=by
  intro x p γ Y D J l q L u v
  let Y₀:=deriv (fun t:ℝ=>(A y).θ (F (t,y))) 0
  let c:=l*(2+l*q)/(1+l*q)^2
  let target:E→L[ℝ]E→L[ℝ]ℝ:=L • (γ-c • ((γ Y).smulRight (γ Y)))
  have hv:physicalSharpArmAxis Y=Y₀:=by ext <;> simp [Y,Y₀,physicalSharpArmAxis,c30rTod5LiftArmScreen,eAxis]
  have nul:Y 0=0 ∧ Y 1=0:=by simp [Y,c30rTod5LiftArmScreen,eAxis]
  have raw:=the_true_signed_canonical_metric_at_the_actual_corner_of_each_mixed_room_uses_the_original_three_ADM_traces_and_the_very_same_measured_angular_generator
     H adm Q qa qb qψ G κ η ep F fc id₀ act y (A y) (R y) (U y) s hs
  have trs:=trueRead y y (U y).center
  have pay(k j:Ix4):chartB ((R y).g s) x (eAxis k) (eAxis j)=target (eAxis k) (eAxis j):=by
    have b:∀w z:E,γ w z=(w 0*z 1+w 1*z 0)/2+
      γ (c30rTod5LiftArmScreen (physicalSharpArmAxis w)) (c30rTod5LiftArmScreen (physicalSharpArmAxis z)):=(A y).true_block.1
    have row(z:E):γ Y z=γ Y (c30rTod5LiftArmScreen (physicalSharpArmAxis z)):=by
      simpa only [nul.1,nul.2,zero_mul,add_zero,zero_div,zero_add,hv] using b Y z
    have Lr:L=actualAngularCapCanonicalFactor s q ((U y).E₀ x) ((U y).B₀ x) ((U y).Ψ₀ x):=by dsimp only [L];rw [trs]
    have first:=raw k j
    change (R y).g s x k j=actualAngularCapCanonicalFactor s q _ _ _ * _ at first
    rw [chartB_axes,first]
    change _=L*(γ (eAxis k) (eAxis j)-c*(γ Y (eAxis k)*γ Y (eAxis j)))
    rw [Lr,b (eAxis k) (eAxis j),row (eAxis k),row (eAxis j)]
    dsimp only [c,l,q,γ,Y,Y₀,x,physicalSharpArmAxis] at *
    ring
  have centre:=formFromRealAxes (chartB ((R y).g s) x) target pay
  have changeRoom:=the_signed_canonical_sharp_four_tensor_on_any_two_fully_or_partly_attained_physical_rindler_rooms_obeys_its_actual_full_rechart_at_every_shared_zero_foot
     H adm Q G κ (A i) (A y) (R i) (R y) y iy (R y).center df s hs u v
  rw [changeRoom,centre]
  change L*(γ (J u) (J v)-c*(γ Y (J u)*γ Y (J v)))=_
  dsimp only [c]
  ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_entire_true_parameter_dependent_mixed_tensor_at_every_label_of_any_registered_signed_room_is_computed_from_the_same_original_three_potentials_and_physical_angle_at_that_label
