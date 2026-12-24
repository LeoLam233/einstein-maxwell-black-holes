import C30RSeatEndsOneFiniteCoverOnTheSameCompactPositiveAngularBodyGivesBothOriginalAndInstalledPowerMarginsAndTheirJointTrueJacobianWindowsR3
namespace EMClassification.C30RSeatEnds
open Set Function Topology Tod4 Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel

theorem the_identical_finite_angular_system_shrinks_to_any_true_material_flight_width_without_replacing_receiving_sets_screens_metric_writers_or_filled_power_witnesses
 {C:Type*}[TopologicalSpace C]{a:C→OpenPartialHomeomorph C Ω}{other:C→Set C}{room:C→Set Ω}
 {O:C→Set E}{μ ν κ η l:ℝ}{P J:C→Set Ω→ℝ→ℝ→Prop}
 (h:ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a other room O μ ν κ η l P J)
 (η':ℝ)(ep:0<η')(kp:0<κ):
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a other room O μ ν κ η' l P J:=by
 classical
 obtain ⟨F,K,δ,m,B,dp,mp,bp,cover,pay⟩:=h
 obtain ⟨d,dpos,ad⟩:=the_actual_compact_angular_foot_stays_in_its_own_genuine_signed_normal_room_for_all_small_closed_switch_radii
   (Set.univ:Set E) isOpen_univ ({(0:Ω)}:Set Ω) (isCompact_singleton) (fun _ _=>mem_univ _) μ ν κ η' l ep kp
 refine ⟨F,K,min δ d,m,B,lt_min dp dpos,mp,bp,cover,?_⟩
 intro i hi
 obtain ⟨ic,inside,kc,kr,adm,r,v,rj,M,rp,vm,jp,Mb,raw,jet⟩:=pay i hi
 refine ⟨ic,inside,kc,kr,?_,r,v,rj,M,(min_le_left _ _).trans rp,vm,(min_le_left _ _).trans jp,Mb,raw,jet⟩
 intro ε εp y hy z hz
 have old:=adm ε ⟨εp.1,εp.2.trans_le (min_le_left _ _)⟩ y hy z hz
 have scalar:=ad ε ⟨εp.1,εp.2.trans_le (min_le_right _ _)⟩ (0:Ω) (mem_singleton _) z hz
 exact ⟨old.1,scalar.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_identical_finite_angular_system_shrinks_to_any_true_material_flight_width_without_replacing_receiving_sets_screens_metric_writers_or_filled_power_witnesses
