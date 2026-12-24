import C30RSeatEndsThePhysicalClockOnTheVerySameGluedNormalTubeOverItsAttainedMiddleIsTheMeasuredOriginalBoostOfItsOwnReceivingMarkedFootR2
import C30RSeatEndsTheTrueStationaryActionInEachNamedArmOfTheSamePhysicalTubeIsAJointGermInBothItsOriginalAngularLabelAndItsPositiveNormalVectorR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_same_genuine_stationary_flow_and_reciprocal_observer_gain_on_the_attained_middle_move_all_nearby_angular_labels_and_both_normal_coordinates_jointly_in_the_original_glued_reader
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (act:∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (hp:∀m,0<h m)(sys:TrueMeasuredBoostSystem H B)
    (F:StationaryFlow ↥c.val)(fr:∀s y,(F.eval s y).val=P s y.val)
    (W:Set ↥c.val)(wo:IsOpen W)(wu:W⊆Subtype.val ⁻¹' U)(iv:∀s y,F.eval s y∈W↔y∈W)
    (f:Ω×↥c.val→M)(s:ℝ)(g:↥c.val→ℝ)(y:↥c.val)(ym:y∈W)(fc:Continuous (F.eval s))
    (gc:ContinuousAt g y)(gp:∀z,0<g z)(price:∀z (j:z∈W),g z=theGenuineMarkedMiddleGain B h s (b ⟨z.val,wu j⟩))
    (inside:∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z∈H.outside)
    (read:∀z∈W,∀ᶠ w:Ω×↥c.val in 𝓝 (0,z),0<w.1.1→0<w.1.2→f w=partialMaterialMiddleFlight R c U b B h w):
    samePhysicalJointAngularBoostGerm H.flow.eval F.eval f s y g:=by
  classical
  let C:=↥c.val
  let FF:=fun z:Ω×C=>((g z.2*z.1.1,z.1.2/g z.2),F.eval s z.2)
  have now:ContinuousAt FF (0,y):=by
    have cc:ContinuousAt (fun z:Ω×C=>g z.2) (0,y):=gc.tendsto.comp (continuous_snd.tendsto ((0:Ω),y))
    exact ((cc.mul (continuousAt_fst.comp (f:=Prod.fst) continuousAt_fst)).prodMk ((continuousAt_snd.comp (f:=Prod.fst) continuousAt_fst).div cc (gp y).ne')).prodMk (fc.continuousAt.comp (f:=Prod.snd) continuousAt_snd)
  have f0:FF (0,y)=(0,F.eval s y):=by simp [FF]
  have ft:Tendsto FF (𝓝 (0,y)) (𝓝 (0,F.eval s y)):=f0 ▸ now.tendsto
  obtain ⟨_,_,_,law⟩:=on_the_actual_attained_material_middle_every_exterior_value_of_its_registered_normal_exponential_translates_with_the_true_stationary_clock_and_measured_gain B h hp sys
  have openW:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2∈W:=continuous_snd.continuousAt.eventually (wo.mem_nhds ym)
  filter_upwards [inside,openW,read _ ym,ft.eventually (read _ ((iv s y).2 ym))] with z physical zm source target
  intro aa bb
  have rm:F.eval s z.2∈W:=(iv s z.2).2 zm
  let m:=b (⟨z.2.val,wu zm⟩:U)
  let m':=b (⟨(F.eval s z.2).val,wu rm⟩:U)
  have mm:m'=H.originalDoubleKillingLabel s m:=act _ s _ (fr s z.2)
  let J:=fun (a b:ℝ)(m:H.originalPhysicalSeparatedDoubleSurface)=>H.actualExpBase (m.val.point,a • (B m).gaugedOutgoing (h m)+b • (B m).gaugedIncoming (h m))
  have fs:f z=J z.1.1 z.1.2 m:=by simpa only [partialMaterialMiddleFlight,dif_pos (show z.2.val∈U from wu zm),J,m] using source aa bb
  have out:J z.1.1 z.1.2 m∈H.outside:=fs ▸ physical aa bb
  have ff:f (FF z)=J (g z.2*z.1.1) (z.1.2/g z.2) m':=by
    simpa only [partialMaterialMiddleFlight,FF,dif_pos (show (F.eval s z.2).val∈U from wu rm),J,m'] using target (mul_pos (gp _) aa) (div_pos bb (gp _))
  change H.flow.eval s (f z)=f (FF z)
  rw [fs,ff,mm,price _ zm]
  exact law s m _ _ out
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_stationary_flow_and_reciprocal_observer_gain_on_the_attained_middle_move_all_nearby_angular_labels_and_both_normal_coordinates_jointly_in_the_original_glued_reader
