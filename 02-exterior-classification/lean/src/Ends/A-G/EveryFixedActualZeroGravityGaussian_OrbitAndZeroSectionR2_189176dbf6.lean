import C30RSeatEndsTheActualExtremeTravelCapKeepsTheFullOriginalNormalizedChargedModelAndBothTrueAngularMotionsOnItsOwnGaussianAndAngularScreen
import C30RSeatEndsTheUnchangedGlobalProductClockActuallyReadsTheNormalizedScaledTimeOfTheVerySameExtremeGaussianThroughoutItsCompleteDeepStationarySaturation
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


set_option maxHeartbeats 0 in
theorem the_same_previously_selected_extreme_material_density_and_original_old_clock_identify_the_full_counted_Gaussian_velocity_and_radius_on_their_whole_deep_stationary_event_domain
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ)(write:ℝ→↥c.val→M):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)(Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ →
    (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y)→
    ∃w>0,∀r∈Ioo (0:ℝ) w,∀v y,J r (v,y)∈H.outside ∧
    c30rTod5OriginalADMAffineClock N₀ (J r (v,y))=orientedStationaryTime up (v+Γ y/r):=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  intro J A Γ W Φ complete zero
  obtain ⟨_,gs,gp,_,_,invP,_,_,_,init,_,grp,inv,_,_,_,comm,wr⟩:=complete
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,δ,dp,fl⟩:=model
  have fly:∀r∈Ioo (0:ℝ) δ,∀y:ℝ×↥c.val,∀s,J r (y.1+s,D.P.eval s y.2)=H.flow.eval (orientedStationaryTime up s) (J r y):=by
    intro r hr y s
    exact (fl r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ y).2.1 s
  obtain ⟨Amax,bound⟩:=(isCompact_range gs.continuous).bddAbove
  let G:=max Amax 0+1
  have Gp:0<G:=by have z:=le_max_right Amax (0:ℝ);dsimp [G];linarith
  let E₀:=fun (x v:ℝ)(θ:↥c.val)=>let y:=Φ (θ,-Real.log x);J (Γ y*x) (v-1/x,y)
  apply the_actual_charged_Gaussian_writer_of_the_matched_extreme_cap_reads_the_literal_global_stationary_product_clock_before_rescaling_without_choosing_a_second_density
    N₀ D.P up J Γ gs.continuous gp Φ init grp (fun s y=>e.symm (s,y)) l (δ/G) (div_pos dp Gp)
  · intro s hs y
    rw [zero s hs y,wr s y]
    simp only [Real.log_exp,neg_neg,inv,zero_sub,one_div,←Real.exp_neg]
  · intro σ x hx t y
    let y₀:=Φ (y,-Real.log x)
    have byΓ:Γ y₀≤G:=((bound ⟨y₀,rfl⟩).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hr:Γ y₀*x∈Ioo (0:ℝ) δ:=
       ⟨mul_pos (gp _) hx.1,(mul_le_mul_of_nonneg_right byΓ hx.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ Gp).mp hx.2)⟩
    have tsg:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
    have raw:=fly (Γ y₀*x) hr (-1/x,y₀) (σ*t)
    change H.flow.eval t (J (Γ y₀*x) (0-1/x,y₀))=J (Γ (Φ (D.P.eval (σ*t) y,-Real.log x))*x) (σ*t-1/x,Φ (D.P.eval (σ*t) y,-Real.log x))
    rw [←comm,invP]
    rw [tsg] at raw
    have vt:(-1:ℝ)/x+σ*t=σ*t-1/x:=by ring
    have vz:(0:ℝ)-1/x=(-1)/x:=by ring
    rw [vz]
    simpa only [Prod.fst,Prod.snd,vt] using raw.symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_same_previously_selected_extreme_material_density_and_original_old_clock_identify_the_full_counted_Gaussian_velocity_and_radius_on_their_whole_deep_stationary_event_domain
