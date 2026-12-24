import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2
import C30RSeatEndsTheSameActualOrdinaryGaussianSharpRimHasOneClosedPhysicalAngularCoverOneLateTruncationAndUniformConstantsForBothInstalledPowerBarriersAndTheWholeMetricJetR2
namespace EMClassification.C30RSeatEnds
open Set Function Topology Tod4 Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel

/-- These are actual domain statements at the very points at which the
Rindler first jets and mean curvatures are evaluated, including both seams. -/
def actualPhysicalPowerOriginAdmission (O:Set E)(μ ν κ η l:ℝ)(U:Set Ω)(δ:ℝ):Prop:=
 ∀ε∈Ioo (0:ℝ) δ,∀y∈U,∀z∈originalClosedPowerAxisWindow,
  let r:=ε*axisRead 1 z
  c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z∈O ∧
  r∈Ioo (0:ℝ) η ∧ (κ/2)*r^2<η ∧ l < -Real.log r ∧
  (r*Real.exp (κ*axisRead 0 z),r*Real.exp (-(κ*axisRead 0 z)))∈truePositiveNormalSquare η

def ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains {C:Type*}[TopologicalSpace C]
 (a:C→OpenPartialHomeomorph C Ω)(other:C→Set C)(room:C→Set Ω)
 (O:C→Set E)(μ ν κ η l:ℝ)(P J:C→Set Ω→ℝ→ℝ→Prop):Prop:=
 ∃(F:Finset C)(K:C→Set C)(δ m₀ B:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B ∧
 (∀y,∃i∈F,y∈K i) ∧ ∀i∈F,IsCompact (K i) ∧ K i⊆(a i).source∩other i ∧
 IsCompact ((a i) '' K i) ∧ (a i) '' K i⊆room i ∧
 actualPhysicalPowerOriginAdmission (O i) μ ν κ η l ((a i) '' K i) δ ∧
 ∃rp m rj M:ℝ,δ≤rp ∧ m₀≤m ∧ δ≤rj ∧ M≤B ∧ P i ((a i) '' K i) rp m ∧ J i ((a i) '' K i) rj M

theorem the_whole_compact_physical_angle_has_a_single_installed_receiving_cover_for_both_barriers_their_full_first_jet_and_the_actual_domain_of_every_test_point
 {C:Type*}[TopologicalSpace C][CompactSpace C]
 (a:C→OpenPartialHomeomorph C Ω)(live:∀i,i∈(a i).source)
 (other:C→Set C)(otherOpen:∀i,IsOpen (other i))(otherLive:∀i,i∈other i)
 (room:C→Set Ω)(ro:∀i,IsOpen (room i))(sr:∀i,a i i∈room i)
 (O:C→Set E)(oo:∀i,IsOpen (O i))(foot:∀i,c30rTod5LiftArmScreen (a i i)∈O i)
 (μ ν κ η l:ℝ)(ηp:0<η)(kp:0<κ)(P J:C→Set Ω→ℝ→ℝ→Prop)
 (localPrice:∀i:C,∀U:Set Ω,IsCompact U→U⊆room i→(∃r>0,∃m>0,P i U r m)∧(∃r>0,∃b≥0,J i U r b)):
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a other room O μ ν κ η l P J:=by
 classical
 have continuous:Continuous c30rTod5LiftArmScreen:=(continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
 let U (i:C):Set Ω:=room i∩c30rTod5LiftArmScreen ⁻¹'(O i)
 have uo(i:C):IsOpen (U i):=(ro i).inter ((oo i).preimage continuous)
 have own(i:C):a i i∈U i:=⟨sr i,foot i⟩
 let P' (i:C)(K:Set Ω)(d m:ℝ):Prop:=(∃r≥d,P i K r m) ∧ actualPhysicalPowerOriginAdmission (O i) μ ν κ η l K d
 have loc(i:C)(K:Set Ω)(kc:IsCompact K)(ku:K⊆U i):
     (∃d>0,∃m>0,P' i K d m)∧(∃d>0,∃b≥0,J i K d b):=by
   obtain ⟨⟨r,rp,m,mp,paid⟩,jet⟩:=localPrice i K kc (fun y h=>(ku h).1)
   obtain ⟨d,dp,dom⟩:=the_actual_compact_angular_foot_stays_in_its_own_genuine_signed_normal_room_for_all_small_closed_switch_radii
      (O i) (oo i) K kc (fun y h=>(ku h).2) μ ν κ η l ηp kp
   refine ⟨⟨min r d,lt_min rp dp,m,mp,⟨r,min_le_left _ _,paid⟩,?_⟩,jet⟩
   intro ε hε y hy z hz
   exact dom ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩ y hy z hz
 obtain ⟨F,K,d,m₀,B,dp,m₀p,bp,cover,bounds⟩:=
   the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
     a live other otherOpen otherLive U uo own P' J loc
 refine ⟨F,K,d,m₀,B,dp,m₀p,bp,cover,?_⟩
 intro i hi
 obtain ⟨ic,inside,kc,ki,r,m,rj,M,dr,m₀m,dj,mb,⟨⟨rp,rpge,paid⟩,admits⟩,jet⟩:=bounds i hi
 refine ⟨ic,inside,kc,fun y hy=>(ki hy).1,?_,rp,m,rj,M,dr.trans rpge,m₀m,dj,mb,paid,jet⟩
 intro ε hε y hy z hz
 exact admits ε ⟨hε.1,hε.2.trans_le dr⟩ y hy z hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_compact_physical_angle_has_a_single_installed_receiving_cover_for_both_barriers_their_full_first_jet_and_the_actual_domain_of_every_test_point
