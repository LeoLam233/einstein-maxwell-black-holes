import C30RTod6TheActualPositiveOriginalObserverSamplesAndTheirThreeMeasuredMovingFirstJetsReallyRegisterOnTheClosedEndpointMaterialCoverWithoutAnyOutsidePhysicalParameter
import C30RTod6TheGenuineInverseMeridianOfOnePuncturedComparisonLimitProducesItsSmoothSpatialRegraphAndExactTimeMixingImmersionOnEveryTruePositiveRadius

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)

def c30rTod6ActualBoostedMeridianRead (t:ℝ)(p:P):E:=
 c30rTod5CanonicalTravelSlots.symm (p.1*Real.sinh t,p.1*Real.cosh t,p.2)

theorem c30rTod6_the_true_hyperbolic_meridian_hits_its_very_angular_point_at_zero_radius_without_positing_a_spacetime_corner (t:ℝ)(y:Ω):
 c30rTod6ActualBoostedMeridianRead t (0,y)=actualAxisRepack.symm (0,c30rTod6ActualRegularAngularPoint (0,y)):=by
 let v:=c30rTod6ActualRegularAngularPoint (0,y)
 have z0:v 0=0:=by simp [v,c30rTod6ActualRegularAngularPoint,endUnitAxis]
 have z1:v 1=y.1:=by simp [v,c30rTod6ActualRegularAngularPoint,endUnitAxis]
 have z2:v 2=y.2:=by simp [v,c30rTod6ActualRegularAngularPoint,endUnitAxis]
 obtain ⟨top,sp⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),v)
 change c30rTod6ActualBoostedMeridianRead t (0,y)=actualAxisRepack.symm (0,v)
 apply PiLp.ext;intro i;fin_cases i
 · change 0*Real.sinh t=(actualAxisRepack.symm (0,v)) 0
   rw [zero_mul];exact top.symm
 · change 0*Real.cosh t=(actualAxisRepack.symm (0,v)) (0:Ix3).succ
   rw [zero_mul];exact z0.symm.trans (sp 0).symm
 · change y.1=(actualAxisRepack.symm (0,v)) (1:Ix3).succ;exact z1.symm.trans (sp 1).symm
 · change y.2=(actualAxisRepack.symm (0,v)) (2:Ix3).succ;exact z2.symm.trans (sp 2).symm

/-- An actual signed regular spacetime neighbourhood and an initial punctured
angular chart suffice. First obtain a full positive hyperbolic sub-tube for
*all* bounded time heights, with no limit of the height at the axis. Only
then pick a genuine regular spatial radius so every subsequently chosen
positive half-ball maps into the inverse meridian's half-domain. -/
theorem c30rTod6_one_bounded_physical_boost_and_one_original_open_signed_room_give_both_the_punctured_angular_domain_and_the_eventual_regular_ball_without_a_domain_matching_hypothesis
 (W:Opens E)(y:Ω)(O:Opens Ω)(yo:y∈O)(B cap dmax:ℝ)(cp:0<cap)(dp:0<dmax)
 (contains:actualAxisRepack.symm (0,c30rTod6ActualRegularAngularPoint (0,y))∈W):
 ∃(O₁:Opens Ω)(δ:ℝ),y∈O₁ ∧ (O₁:Set Ω)⊆O ∧ 0<δ ∧ δ<cap ∧
  (∀ρ∈Ioo (0:ℝ) δ,∀ζ∈O₁,∀t:ℝ,|t|≤B→c30rTod6ActualBoostedMeridianRead t (ρ,ζ)∈W) ∧
  ∃d>0,d<dmax ∧ ∀b:ℝ,b≤d→MapsTo c30rTod6TrueRegularSpatialFoot
    (ball (c30rTod6ActualRegularAngularPoint (0,y)) b∩actualGraphFaceHalf)
    (Ioo (0:ℝ) (δ/2)×ˢ(O₁:Set Ω)):=by
 let q₀:P:=(0,y)
 let Evt:ℝ×P→E:=fun q=>c30rTod6ActualBoostedMeridianRead q.1 q.2
 have sm:Continuous Evt:=by
   exact c30rTod5CanonicalTravelSlots.symm.continuous.comp
    (((continuous_fst.comp continuous_snd).mul (Real.continuous_sinh.comp continuous_fst)).prodMk
    (((continuous_fst.comp continuous_snd).mul (Real.continuous_cosh.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd)))
 have inc:Icc (-B) B×ˢ({q₀}:Set P)⊆Evt ⁻¹' (W:Set E):=by
   rintro ⟨t,q⟩ ⟨_,hq⟩
   have eq:q=q₀:=Set.mem_singleton_iff.mp hq
   change c30rTod6ActualBoostedMeridianRead t q∈W
   rw [eq,show q₀=(0,y) from rfl,c30rTod6_the_true_hyperbolic_meridian_hits_its_very_angular_point_at_zero_radius_without_positing_a_spacetime_corner]
   exact contains
 obtain ⟨T,D,_,Do,box,point,tube⟩:=generalized_tube_lemma (show IsCompact (Icc (-B) B) from isCompact_Icc) (show IsCompact ({q₀}:Set P) from isCompact_singleton) (W.isOpen.preimage sm) inc
 have qD:q₀∈D:=point (Set.mem_singleton q₀)
 obtain ⟨r,rp,br⟩:=Metric.mem_nhds_iff.mp (Do.mem_nhds qD)
 let δ:=min (r/2) (cap/2)
 have δp:0<δ:=lt_min (half_pos rp) (half_pos cp)
 have δr:δ<r:=(min_le_left _ _).trans_lt (half_lt_self rp)
 have δc:δ<cap:=(min_le_right _ _).trans_lt (half_lt_self cp)
 let O₁:Opens Ω:=⟨(O:Set Ω)∩ball y (r/2),O.isOpen.inter isOpen_ball⟩
 have yy:y∈O₁:=⟨yo,mem_ball_self (half_pos rp)⟩
 refine ⟨O₁,δ,yy,inter_subset_left,δp,δc,?_,?_⟩
 · intro ρ hρ ζ hζ t ht
   have a:dist ρ (0:ℝ)<r:=by rw [Real.dist_eq,sub_zero,abs_of_pos hρ.1];exact hρ.2.trans δr
   have b:dist ζ y<r:=(show dist ζ y<r/2 from hζ.2).trans (half_lt_self rp)
   have zz:(ρ,ζ)∈ball q₀ r:=by
     change max (dist ρ 0) (dist ζ y)<r
     exact max_lt a b
   exact tube (show (t,(ρ,ζ))∈T×ˢD from ⟨box (abs_le.mp ht),br zz⟩)
 · let Pre:=Ioo (-(δ/2)) (δ/2)×ˢ(O₁:Set Ω)
   let z:=c30rTod6ActualRegularAngularPoint (0,y)
   have sz:c30rTod6TrueRegularSpatialFoot z=(0,y):=by
     ext <;> simp [c30rTod6TrueRegularSpatialFoot,z,c30rTod6ActualRegularAngularPoint,endUnitAxis]
   have atz:z∈c30rTod6TrueRegularSpatialFoot ⁻¹' Pre:=by
     change c30rTod6TrueRegularSpatialFoot z∈Pre
     rw [sz];exact ⟨⟨neg_lt_zero.mpr (half_pos δp),half_pos δp⟩,yy⟩
   have op:IsOpen Pre:=isOpen_Ioo.prod O₁.isOpen
   have sc:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader.continuous
   obtain ⟨h,hp,room⟩:=Metric.mem_nhds_iff.mp ((op.preimage sc).mem_nhds atz)
   let d:=min (h/2) (dmax/2)
   refine ⟨d,lt_min (half_pos hp) (half_pos dp),(min_le_right _ _).trans_lt (half_lt_self dp),?_⟩
   intro b hb x hx
   have old:x∈ball z h:= (ball_subset_ball (hb.trans ((min_le_left _ _).trans (half_le_self hp.le)))) hx.1
   have out:=room old
   exact ⟨⟨hx.2,out.1.2⟩,out.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_bounded_physical_boost_and_one_original_open_signed_room_give_both_the_punctured_angular_domain_and_the_eventual_regular_ball_without_a_domain_matching_hypothesis
