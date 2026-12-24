import C30RTod5TheOriginalExtremeFixedAlphaChangeHasAnActualSmoothLocalInverseAndExactTimeAndRadiusAxesR3
import C30RTod5OneGenuineOpenFixedAlphaExtremeRoomContainsAConvexPhysicalReserveAndAllTheLateSmallOldRoofsOnOneWholeComparisonBall

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- Fix an actual material angle and the physical radius ratio one.
Both the launch-coordinate change and its inverse are evaluated
only in the original angle chart. A compact buffer can be fixed
immediately, before choosing any small physical dilation. -/
theorem c30rTod5_each_true_extreme_fixed_alpha_zero_event_in_its_original_receiving_angle_owns_one_compact_four_room_and_its_actual_raw_image
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (y:C)(ya:y∈a.source)(ρ:ℝ)(ρp:0<ρ):
    let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
    let Uraw:=π ⁻¹' (Ioo (1/2:ℝ) (2:ℝ)×ˢball (a y) ρ)
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let p:V:=endUnitAxis 0+(a y).1•endUnitAxis 1+(a y).2•endUnitAxis 2
    let z:=actualAxisRepack.symm (0,p)
    let O:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)
    ∃b>0,let W:=ball z b;
      let K:=closedBall z b;
      let L:=Ψ '' K;
      K⊆O ∧ IsCompact K ∧ IsCompact L ∧ L⊆Uraw ∧ MapsTo Ψ W Uraw ∧
      z∈W ∧ p 0=1 ∧ (p 1,p 2)=a y:=by
  intro π Uraw Ψ p z O
  obtain ⟨Oo,_,ΨS,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ (-1) Fs as bs zero add
  have row:p 0=1 ∧ (p 1,p 2)=a y:=by
    simp [p,endUnitAxis,PiLp.add_apply,PiLp.smul_apply]
  have slots:c30rTod5CanonicalTravelSlots z=(0,1,a y):=by
    change (0,p 0,(p 1,p 2))=_
    rw [row.1,row.2]
  have rawθ:a y∈a.target:=a.map_source ya
  have phi:Φ (a.symm (a y),(-1:ℝ)*(1*0))=y:=by
    rw [a.left_inv ya,mul_zero,mul_zero,zero]
  have zo:z∈O:=by
    change (c30rTod5CanonicalTravelSlots z).2.2∈a.target ∧
      Φ (a.symm (c30rTod5CanonicalTravelSlots z).2.2,
        (-1)*((c30rTod5CanonicalTravelSlots z).2.1*(c30rTod5CanonicalTravelSlots z).1))∈a.source
    rw [slots]
    exact ⟨rawθ,phi.symm ▸ ya⟩
  have Ψz:c30rTod5CanonicalTravelSlots (Ψ z)=(0,1,a y):=by
    change c30rTod5CanonicalTravelSlots
      (c30rTod5CanonicalTravelSlots.symm
        ((c30rTod5CanonicalTravelSlots z).1,(c30rTod5CanonicalTravelSlots z).2.1,
         a (Φ (a.symm (c30rTod5CanonicalTravelSlots z).2.2,
         (-1)*((c30rTod5CanonicalTravelSlots z).2.1*(c30rTod5CanonicalTravelSlots z).1)))))=_
    rw [c30rTod5CanonicalTravelSlots.apply_symm_apply,slots]
    rw [phi]
  have πΨ:π (Ψ z)=(1,a y):=congrArg Prod.snd Ψz
  have rΨ:Ψ z∈Uraw:=by
    change π (Ψ z)∈Ioo (1/2:ℝ) 2×ˢball (a y) ρ
    rw [πΨ]
    exact ⟨by norm_num,mem_ball_self ρp⟩
  have Uo:IsOpen Uraw:=(isOpen_Ioo.prod isOpen_ball).preimage π.continuous
  have nt:O∩Ψ ⁻¹' Uraw∈𝓝 z:=inter_mem (Oo.mem_nhds zo)
    ((ΨS.continuousOn.continuousAt (Oo.mem_nhds zo)) (Uo.mem_nhds rΨ))
  obtain ⟨s,sp,room⟩:=Metric.mem_nhds_iff.mp nt
  let b:=s/2
  have bp:0<b:=half_pos sp
  let K:=closedBall z b
  have sub:K⊆O∩Ψ ⁻¹' Uraw:=(closedBall_subset_ball (half_lt_self sp)).trans room
  have k:K⊆O:=fun _ h=>(sub h).1
  refine ⟨b,bp,k,isCompact_closedBall _ _,(isCompact_closedBall _ _).image_of_continuousOn (ΨS.continuousOn.mono k),?_,?_,
    mem_ball_self bp,row⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (sub hw).2
  · exact fun w hw=>(sub (ball_subset_closedBall hw)).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_true_extreme_fixed_alpha_zero_event_in_its_original_receiving_angle_owns_one_compact_four_room_and_its_actual_raw_image
