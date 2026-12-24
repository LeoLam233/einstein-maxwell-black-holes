import C30RSeatEndsTheSameCompactPhysicalPowerAndJetCoverAutomaticallyStaysInsideItsActualSignedGaussianWritersAtEveryPointOfBothClosedSwitchEdges
namespace EMClassification.C30RSeatEnds
open Set Function Topology Tod4 Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel

/-- All three estimates use literally the same finite set of receiving
charts, compact angle bodies and positive allowable cutoff. It is not
necessary to match two independently chosen finite covers afterward. -/
def OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet
 {C:Type*}[TopologicalSpace C](a:C→OpenPartialHomeomorph C Ω)(other:C→Set C)(room:C→Set Ω)
 (O:C→Set E)(μ ν κ η l:ℝ)(Raw Active Jet:C→Set Ω→ℝ→ℝ→Prop):Prop:=
 ∃(F:Finset C)(K:C→Set C)(δ m B:ℝ),0<δ ∧ 0<m ∧ 0≤B ∧
 (∀y,∃i∈F,y∈K i) ∧ ∀i∈F,IsCompact (K i) ∧ K i⊆(a i).source∩other i ∧
 IsCompact ((a i) '' K i) ∧ (a i) '' K i⊆room i ∧
 actualPhysicalPowerOriginAdmission (O i) μ ν κ η l ((a i) '' K i) δ ∧
 (∃r v:ℝ,δ≤r ∧ m≤v ∧ Raw i ((a i) '' K i) r v) ∧
 (∃r v:ℝ,δ≤r ∧ m≤v ∧ Active i ((a i) '' K i) r v) ∧
 (∃r v:ℝ,δ≤r ∧ v≤B ∧ Jet i ((a i) '' K i) r v)

theorem the_same_compact_set_of_original_angles_pays_a_single_finite_system_of_real_normal_rooms_at_one_cutoff_for_both_installed_and_retained_power_graph_signs_and_the_identical_first_jet
 {C:Type*}[TopologicalSpace C][CompactSpace C]
 (a:C→OpenPartialHomeomorph C Ω)(live:∀i,i∈(a i).source)
 (other:C→Set C)(otherOpen:∀i,IsOpen (other i))(otherLive:∀i,i∈other i)
 (room:C→Set Ω)(ro:∀i,IsOpen (room i))(sr:∀i,a i i∈room i)
 (O:C→Set E)(oo:∀i,IsOpen (O i))(foot:∀i,c30rTod5LiftArmScreen (a i i)∈O i)
 (μ ν κ η l:ℝ)(ηp:0<η)(kp:0<κ)(Raw Active Jet:C→Set Ω→ℝ→ℝ→Prop)
 (physical:∀i:C,∀K:Set Ω,IsCompact K→K⊆room i→
    (∃d>0,∃m>0,Raw i K d m) ∧ (∃d>0,∃m>0,Active i K d m) ∧ (∃d>0,∃M≥0,Jet i K d M)):
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet a other room O μ ν κ η l Raw Active Jet:=by
 let both (i:C)(U:Set Ω)(d m:ℝ):Prop:=
    (∃r v:ℝ,d≤r ∧ m≤v ∧ Raw i U r v) ∧ (∃r v:ℝ,d≤r ∧ m≤v ∧ Active i U r v)
 have pay(i:C)(K:Set Ω)(kc:IsCompact K)(kr:K⊆room i):
   (∃d>0,∃m>0,both i K d m) ∧ (∃d>0,∃M≥0,Jet i K d M):=by
   obtain ⟨⟨r,rp,v,vp,h⟩,⟨t,tp,w,wp,k⟩,j⟩:=physical i K kc kr
   exact ⟨⟨min r t,lt_min rp tp,min v w,lt_min vp wp,⟨r,v,min_le_left _ _,min_le_left _ _,h⟩,⟨t,w,min_le_right _ _,min_le_right _ _,k⟩⟩,j⟩
 obtain ⟨F,K,δ,m,B,dp,mp,bp,cover,prices⟩:=
   the_whole_compact_physical_angle_has_a_single_installed_receiving_cover_for_both_barriers_their_full_first_jet_and_the_actual_domain_of_every_test_point
     a live other otherOpen otherLive room ro sr O oo foot μ ν κ η l ηp kp both Jet pay
 refine ⟨F,K,δ,m,B,dp,mp,bp,cover,?_⟩
 intro i hi
 obtain ⟨ic,ad,jc,jr,admit,r,v,rj,M,δr,mv,δj,Mb,⟨⟨ro',vo,rro,vvo,h⟩,⟨ra,va,rra,vva,k⟩⟩,jets⟩:=prices i hi
 exact ⟨ic,ad,jc,jr,admit,⟨ro',vo,δr.trans rro,mv.trans vvo,h⟩,⟨ra,va,δr.trans rra,mv.trans vva,k⟩,⟨rj,M,δj,Mb,jets⟩⟩

theorem both_actual_power_readers_and_their_same_opening_and_first_jet_can_be_consumed_directly_by_the_unmodified_and_closed_switch_point_theorems
 {C:Type*}[TopologicalSpace C]{a:C→OpenPartialHomeomorph C Ω}{other:C→Set C}{room:C→Set Ω}
 {O:C→Set E}{μ ν κ η l:ℝ}{Raw Active Jet:C→Set Ω→ℝ→ℝ→Prop}
 (h:OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet a other room O μ ν κ η l Raw Active Jet):
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a other room O μ ν κ η l Raw Jet ∧
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a other room O μ ν κ η l Active Jet:=by
 obtain ⟨F,K,δ,m,B,dp,mp,bp,cover,prices⟩:=h
 constructor
 · refine ⟨F,K,δ,m,B,dp,mp,bp,cover,?_⟩
   intro i hi
   obtain ⟨ic,ad,jc,jr,b,⟨r,v,δr,mv,h⟩,_,rj,M,δj,Mb,jets⟩:=prices i hi
   exact ⟨ic,ad,jc,jr,b,r,v,rj,M,δr,mv,δj,Mb,h,jets⟩
 · refine ⟨F,K,δ,m,B,dp,mp,bp,cover,?_⟩
   intro i hi
   obtain ⟨ic,ad,jc,jr,b,_,⟨r,v,δr,mv,h⟩,rj,M,δj,Mb,jets⟩:=prices i hi
   exact ⟨ic,ad,jc,jr,b,r,v,rj,M,δr,mv,δj,Mb,h,jets⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_compact_set_of_original_angles_pays_a_single_finite_system_of_real_normal_rooms_at_one_cutoff_for_both_installed_and_retained_power_graph_signs_and_the_identical_first_jet
#print axioms EMClassification.C30RSeatEnds.both_actual_power_readers_and_their_same_opening_and_first_jet_can_be_consumed_directly_by_the_unmodified_and_closed_switch_point_theorems
