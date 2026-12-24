import C30RTod6EachActualChargedGaussianPaysItsWholeStationaryAndErnstAmbientBookOnOneOriginalFixedAlphaRoomForBothActualSections
import C30RTod6EveryOriginalMaxwellMetricAndStationaryPrimitiveOnTheSameChargedExtremeWriterOwnsItsTrueAllOrderAmbientJetBound
import C30RTod6TheSameActualFaradayAndStationaryFieldInTheTrueOrientedEndRoomSupplyAllSpatialJetsOfBothHodgeAndCorrectedKomarTensors
import C30RSeatSpin.OriginalPhysicalTheSameCountedExtremeEndDirectlySuppliesItsOriginalAmbientErnstLimitAndAllFivePhysicalFieldBudgetsToTheFinalCylinderR2
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
/-- The six original tensors and the same three scalar potentials, before
evaluation on the moving section. Each is a physical pullback, not a
free field defined by comparison with an unrelated Gaussian solution. -/
def C30RTod6OneOfTheTrueOriginalExtremeForms (o:ActualOrientationOn H.outside)(a b:M→ℝ)
    (F:MetricField M):Prop:=
    F=H.g ∨ F=H.F ∨ F=actualOrientedDual o H.g H.F ∨
    F=actualExteriorOne (fun p=>H.g p (H.T p)) ∨
    F=actualOrientedDual o H.g (actualExteriorOne (fun p=>H.g p (H.T p))) ∨
    F=knActualPhysicalCorrectedRealTwo H o a b ∨ F=actualCorrectedTwistTwo H o a b

set_option maxRecDepth 8192 in
theorem c30rTod6_the_measured_charged_head_of_the_final_section_has_the_actual_metric_Faraday_Komar_and_both_physical_duals_uniformly_in_every_raw_spacetime_jet
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)(o:ActualOrientationOn H.outside):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ∀j:↥i.val,let k:=chartAt Ω j
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
    let x₀:=Ψ (actualAxisRepack.symm (0,p))
    let X:=originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ
    ∃r>0,∃δ>0,let U:=ball x₀ r;let K:=closedBall x₀ (r/2)
    (∀ε∈Ioo (0:ℝ) δ,ContMDiffOn STModel STModel ∞ (X ε) U ∧ MapsTo (X ε) U H.outside ∧
       ∀z∈U,mfderiv STModel STModel (X ε) z (originalSharpCorotatingWrittenVelocity D.P.eval B.up j ε z)=H.T (X ε z)) ∧
     (∀ε∈Ioo (0:ℝ) δ,∀z∈U,let m:=X ε z;let T:=N.a⁻¹ • H.T m
       (1:ℝ)/4≤((1-knActualRawPhysicalMarkedErnst H N m)/2).re ∧ (1:ℝ)/2≤1+H.g m T T) ∧
     (∀a:Ix4,C30RTod6RawChargedFieldJetsOn K U δ (fun ε z=>originalSharpCorotatingWrittenVelocity D.P.eval B.up j ε z a)) ∧
    (∀F:MetricField M,C30RTod6OneOfTheTrueOriginalExtremeForms o adm.electric adm.magnetic F→
      ∀a b:Ix4,C30RTod6RawChargedFieldJetsOn K U δ (fun ε z=>restMassActualNativeSpacetimeTensorPull (X ε) F z a b)) ∧
    ∀m:Fin 3,C30RTod6RawChargedFieldJetsOn K U δ (fun ε z=>originalSharpADMPotentialSlot m
      (adm.electric (X ε z),adm.magnetic (X ε z),adm.twist (X ε z))):=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  intro B geom j k p Ψ x₀ X
  obtain ⟨T₀,fun₀,V₀,n₀,Tp,per,model,A,Jread,complete⟩:=geom
  let J:=fun (r:ℝ)(y:ℝ×↥i.val)=>(if B.up then H else H.horizonTimeReverse).actualExpBase (V₀ y,r • n₀ y)
  have angular:=complete
  obtain ⟨Arooms,gs,gp,pde,_,iP,rad,wr,φS,φ₀,wI,φa,iΦ,gram,perΦ,actual,comm,write⟩:=angular
  have rawPrice:=c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
    adm Qe aQ bQ ψQ R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual J₀ tr (Eventually.of_forall write) trace
  have inputs:=C30RSeatEnds.c30rTod6_the_original_charged_Gaussian_has_jointly_bounded_native_jets_of_its_true_Faraday_metric_Killing_column_and_three_original_ADM_potentials
    adm R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual
  have ai:j∈k.source:=mem_chart_source Ω j
  have ks:ContMDiffOn I₂ I₂ ∞ k k.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=j)
  have ki:ContMDiffOn I₂ I₂ ∞ k.symm k.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=j)
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let ρ:=(A j).d/2
  have ρp:0<ρ:=half_pos (A j).positive.2
  let V:=π ⁻¹' (Ioo (1/2:ℝ) 2×ˢball (k j) ρ)
  let cap:=Icc (1/2:ℝ) 2×ˢclosedBall (k j) ρ
  have Vo:IsOpen V:=(isOpen_Ioo.prod isOpen_ball).preimage π.continuous
  have Cc:IsCompact cap:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have Cp:cap⊆Ioi (0:ℝ)×ˢball (k j) (A j).d:=by
    intro z h
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans_le h.1.1,closedBall_subset_ball (half_lt_self (A j).positive.2) h.2⟩
  have into:V⊆π ⁻¹' cap:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,ball_subset_closedBall hz.2⟩
  obtain ⟨_,_,_,_,_,_,φV,zv,_,_⟩:=c30rTod5_each_true_extreme_fixed_alpha_zero_event_in_its_original_receiving_angle_owns_one_compact_four_room_and_its_actual_raw_image k B.Φ φS ks ki φ₀ φa j ai ρ ρp
  have center:x₀∈V:=φV zv
  obtain ⟨R₀,Rp,ball₀⟩:=Metric.isOpen_iff.mp Vo _ center
  let r:=R₀/2
  have rp:0<r:=half_pos Rp
  let L:=closedBall x₀ r
  let U:=ball x₀ r
  let K:=closedBall x₀ (r/2)
  have Lsub:L⊆V:=(closedBall_subset_ball (half_lt_self Rp)).trans ball₀
  have KL:K⊆L:=closedBall_subset_closedBall (half_le_self rp.le)
  have UL:U⊆L:=ball_subset_closedBall
  have KU:K⊆U:=closedBall_subset_ball (half_lt_self rp)
  obtain ⟨η,ηp,O,oo,lo,mat,met,far,sp,vv⟩:=inputs j L (isCompact_closedBall _ _) (fun z hz=>Cp (into (Lsub hz)))
  obtain ⟨ηd,dp,ν,νp,_,_,_,_,_,_,estimate⟩:=rawPrice j cap Cc Cp
  obtain ⟨_,_,_,_,origDen⟩:=Tod3.C30RSeatFlux.the_actual_extreme_end_on_its_prescribed_physical_radius_angle_annulus_supplies_the_complete_original_ambient_input_for_the_final_measured_cylinder
    N R i B.up ⟨T₀,Tp,per⟩ T₀ Tp D ch fun₀ V₀ n₀ model cycles A Arooms B.Γ gs gp pde rad B.W B.Φ wr φS φ₀ wI φa iΦ gram perΦ iP comm actual
  obtain ⟨_,_,_,_,_,_,budget,_,late⟩:=origDen j cap Cc Cp
  obtain ⟨M₀,late₀⟩:=Filter.eventually_atTop.1 late
  let δ:=min (min η ηd) (Real.exp (-M₀))
  have δp:0<δ:=lt_min (lt_min ηp dp) (Real.exp_pos _)
  let Id:=Ioo (0:ℝ) δ
  have sm₁(t:Id):t.val∈Ioo (0:ℝ) η:=⟨t.property.1,t.property.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have sm₂(t:Id):t.val∈Ioo (0:ℝ) ηd:=⟨t.property.1,t.property.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have dst(t:Id)(z:E)(hz:z∈U):
      (1:ℝ)/4≤((1-knActualRawPhysicalMarkedErnst H N (X t.val z))/2).re ∧
      (1:ℝ)/2≤1+H.g (X t.val z) (N.a⁻¹ • H.T (X t.val z)) (N.a⁻¹ • H.T (X t.val z)):=by
    have li:= (Real.log_lt_iff_lt_exp t.property.1).mpr (t.property.2.trans_le (min_le_right _ _))
    have lower:M₀≤ -Real.log t.val:=by linarith only [li]
    obtain ⟨_,_,_,_,_,_,small₁,small₂,_⟩:=late₀ _ lower z (into (Lsub (UL hz)))
    have time : Real.exp (- -Real.log t.val)=t.val := by rw [neg_neg,Real.exp_log t.property.1]
    let price (s:ℝ) : Prop := let m:=originalChargedScaledCorotatingEvent J j B.Γ B.Φ s z
      (1:ℝ)/4≤((1-knActualRawPhysicalMarkedErnst H N m)/2).re ∧ (1:ℝ)/2≤1+H.g m (N.a⁻¹ • H.T m) (N.a⁻¹ • H.T m)
    have previous:price (Real.exp (- -Real.log t.val)) := ⟨small₁,small₂⟩
    have sameX : X t.val=originalChargedScaledCorotatingEvent J j B.Γ B.Φ t.val := by simp only [X,J,Jread]
    rw [sameX]
    exact (congrArg price time).mp previous
  let G:=fun t:Id=>restMassActualNativeSpacetimeTensorPull (X t.val) H.g
  let T:=fun t:Id=>originalSharpCorotatingWrittenVelocity D.P.eval B.up j t.val
  have orig:∀t:Id,ContMDiffOn STModel STModel ∞ (X t.val) U ∧ MapsTo (X t.val) U H.outside ∧
      ∀z∈U,mfderiv STModel STModel (X t.val) z (T t z)=H.T (X t.val z):=by
    intro t
    obtain ⟨a,b,c⟩:=mat t.val (sm₁ t)
    have uO:=UL.trans lo
    have sameX : X t.val=originalChargedScaledCorotatingEvent J j B.Γ B.Φ t.val := by simp only [X,J,Jread]
    rw [sameX]
    exact ⟨a.mono uO,b.mono_left uO,fun z hz=>c z (uO hz)⟩
  have guarded(t:Id)(x:E)(hx:x∈U):(G t x).det≤ -ν:=by
    have Hdet:=(estimate t.val (sm₂ t) 1 ⟨zero_le_one,le_rfl⟩ x (into (Lsub (UL hx)))).1
    simpa only [G,X,Jread,c30rSharpIdentityAtOriginalParameter Qe] using Hdet
  have transfer(f:ℝ→E→ℝ)(h:C30RTod6RawChargedFieldJetsOn L O η f):
      C30RTod6EndFieldJets (⊤:Filter Id) U K (fun t=>f t.val):=by
    refine ⟨fun t=>(h.1 t.val (sm₁ t)).mono (UL.trans lo),?_⟩
    intro n
    obtain ⟨b,bp,hb⟩:=h.2 n
    exact ⟨b,bp,Eventually.of_forall (fun t z hK=>hb t.val (sm₁ t) z (KL hK))⟩
  have lift(f:ℝ→E→ℝ)(h:C30RTod6EndFieldJets (⊤:Filter Id) U K (fun t=>f t.val)):
      C30RTod6RawChargedFieldJetsOn K U δ f:=by
    refine ⟨fun t ht=>h.1 ⟨t,ht⟩,?_⟩
    intro n
    obtain ⟨b,bp,hb⟩:=h.2 n
    exact ⟨b,bp,fun t ht=>Filter.eventually_top.mp hb (⟨t,ht⟩:Id)⟩
  have gt(a b:Ix4):C30RTod6EndFieldJets (⊤:Filter Id) U K (fun t z=>G t z a b):=by
    simpa only [G,X,Jread] using transfer _ (met a b)
  have ft(a b:Ix4):C30RTod6EndFieldJets (⊤:Filter Id) U K (fun t z=>restMassActualNativeSpacetimeTensorPull (X t.val) H.F z a b):=by
    simpa only [X,Jread] using transfer _ (far a b)
  have st(a:Ix4):C30RTod6EndFieldJets (⊤:Filter Id) U K (fun t z=>T t z a):=transfer _ (sp a)
  have at₀(m:Fin 3):C30RTod6EndFieldJets (⊤:Filter Id) U K (fun t z=>originalSharpADMPotentialSlot m
      (adm.electric (X t.val z),adm.magnetic (X t.val z),adm.twist (X t.val z))):=by
    simpa only [X,Jread] using transfer _ (vv m)
  have smoothT(t:Id):ContDiffOn ℝ ∞ (T t) U:=by
    have smoothSum:ContDiffOn ℝ ∞ (fun z=>∑a:Ix4,(T t z a) • eAxis a) U:=
      ContDiffOn.sum (fun a (_:a∈(Finset.univ:Finset Ix4))=>((st a).1 t).smul contDiffOn_const)
    exact smoothSum.congr (fun z _=>(sum_smul_eAxis (T t z)).symm)
  have all:=c30rTod6_the_original_two_oriented_Maxwell_and_corrected_Komar_pairs_in_a_true_charged_room_have_every_spatial_jet_from_the_fields_of_the_same_writer
    H o adm.electric adm.magnetic (⊤:Filter Id) U K isOpen_ball (convex_ball x₀ r).isPreconnected x₀ (mem_ball_self rp) KU
    (fun t:Id=>X t.val) T (fun t=>(orig t).1) (fun t=>(orig t).2.1) smoothT (fun t=>(orig t).2.2)
    ν νp guarded gt ft st (at₀ 0) (at₀ 1)
  refine ⟨r,rp,δ,δp,(fun ε hε=>orig ⟨ε,hε⟩),(fun ε hε=>dst ⟨ε,hε⟩),(fun a=>lift _ (st a)),?_,fun m=>lift _ (at₀ m)⟩
  intro F hF a b
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lift _ (gt a b)
  · exact lift _ (ft a b)
  · exact lift _ (all a b).1
  · exact lift _ (all a b).2.1
  · exact lift _ (all a b).2.2.1
  · exact lift _ (all a b).2.2.2.1
  · exact lift _ (all a b).2.2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_measured_charged_head_of_the_final_section_has_the_actual_metric_Faraday_Komar_and_both_physical_duals_uniformly_in_every_raw_spacetime_jet
