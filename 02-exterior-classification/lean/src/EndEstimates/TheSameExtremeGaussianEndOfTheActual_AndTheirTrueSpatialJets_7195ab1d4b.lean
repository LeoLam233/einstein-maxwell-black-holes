import C30RTod6TheOriginalMeasuredExtremeGaussianRestrictsItsWholeSpacetimeFieldAndDerivativeBookToTheLiteralMovingFinalRoof
import C30RTod6ThePulledBackProjectiveFieldsOfTheSameTrueUncutSectionAndItsShiftKeepEverySpatialDerivativeOnTheActualChargedEnd
import C30RTod6TheOneActualDegenerateEndOfBothChosenPhysicalGraphsHasItsOriginalChargedCylinderAndBothLapsesAtEverySubcriticalSpatialOrder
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

def C30RTod6TheActualChargedRoofReadsAllTheHorizontalPhysicalFieldsAtEverySpatialJet
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    {C:Type*}[TopologicalSpace C](ch:ChartedSpace Ω C)(e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(l:ℝ):
    letI:=ch
    C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l→(ℝ×C→ℝ)→(Q→ℝ)→C→Prop:=by
  letI:=ch
  exact fun B hf u j=>
    let k:=chartAt Ω j
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
    let X:=originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ
    let h:=fun ε (x:V₃)=>ε*hf (-Real.log (ε*x 0),k.symm (x 1,x 2))
    let g:=fun ε=>Ψ∘actualGraphTiltedRepackImmersion (h ε)
    let q:=c30rTod6MarkedFixedAlphaGraphPoint e rot B.Φ k hf
    let σ:=fun p:Q=>N.product (u p,p)
    ∃r>0,∃η>0,
      (∀ε∈Ioo (0:ℝ) η,∀x∈ball p r,X ε (g ε x)=(σ (q ε x)).val ∧ q ε x∈e.source) ∧
      ∀θ:ℝ,∀(ι:Type)(L:Filter ι)(ε:ι→ℝ),(∀t,ε t∈Ioo (0:ℝ) η)→Tendsto ε L (𝓝[>] (0:ℝ))→
        C30RTod6ActualHorizontalFieldJetsOfTheGivenUncutSection N σ θ L (ball p r) (closedBall p (r/2))
          (fun t=>X (ε t)∘g (ε t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem c30rTod6_the_actual_charged_roof_of_the_selected_final_section_carries_every_spatial_derivative_of_both_true_Maxwell_pairs_and_all_its_original_flux_and_shift_rows
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)(unit:N.a=1)
    (na:N.electric=adm.electric)(nb:N.magnetic=adm.magnetic)(nt:N.twist=adm.twist)
    (a:ℝ)(target:e.target=Ioi a×ˢ(univ:Set ↥i.val))(u:Q→ℝ):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u→
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ∀(b:ℝ),max a l<b→∀(h:ℝ×↥i.val→ℝ),ContMDiffOn I₃ RModel ∞ h (Ioi b×ˢ(univ:Set ↥i.val))→
    (∀d>b,∀α,h (d,α)=orientedStationaryTime B.up 1*u (e.symm (d,D.P.eval (-h (d,α)) (B.Φ (α,-(Real.exp (-d)*h (d,α)))))))→
    ∀j:↥i.val,let k:=chartAt Ω j
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
      let w:=fun ε (x:V₃)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
      ∀r>0,(∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
      ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ)→C30RTod6TheActualChargedRoofReadsAllTheHorizontalPhysicalFieldsAtEverySpatialJet N Qe ch e D.P l B h u j:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro us B geom b earlier h hs hb j k p w r rp rate
  obtain ⟨d,dp,_,η,ep,atGraph,book⟩:=c30rTod6_the_actual_moving_roof_of_the_final_section_pulls_its_whole_true_spacetime_field_book_and_all_three_tangent_columns_to_one_spatial_room
     adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap a target u B geom b earlier h hs hb j r rp rate
  let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
  let X:=originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ
  let g:=fun ε=>Ψ∘actualGraphTiltedRepackImmersion (w ε)
  let q:=c30rTod6MarkedFixedAlphaGraphPoint e D.P B.Φ k h
  let σ:=fun q:Q=>N.product (u q,q)
  have σs:ContMDiff CutModel STModel ∞ σ:=N.productSmooth.comp (us.prodMk contMDiff_id)
  have sec(q:Q):H.actualOrbitProjection (σ q)=q:=N.orbit (u q) q
  refine ⟨d,dp,η,ep,fun t ht x hx=>⟨(atGraph t ht x hx).1,(atGraph t ht x hx).2.1⟩,?_⟩
  intro θ ι L ε dir small
  obtain ⟨gc,dc,tc,fc,pc⟩:=book ι L ε dir small
  let T:=fun t x=>originalSharpCorotatingWrittenVelocity D.P.eval B.up j (ε t) (g (ε t) x)
  refine c30rTod6_the_actual_original_horizontal_fields_are_measured_on_the_very_same_moving_uncut_graph_in_all_their_spatial_derivatives_including_its_physical_shift
    N unit θ σ sec σs L (ball p d) (closedBall p (d/2)) isOpen_ball (closedBall_subset_ball (half_lt_self dp))
    (fun t=>X (ε t)) (fun t=>g (ε t)) T ?_ gc dc tc ?_ ?_ ?_ ?_
  · intro t x hx
    have a₀:=atGraph (ε t) (dir t) x hx
    refine ⟨⟨q (ε t) x,a₀.1⟩,a₀.2.2.1,?_,a₀.2.2.2.2⟩
    simpa only [T,X,g,Ψ,w,k,Function.comp_apply,unit,inv_one,one_smul] using a₀.2.2.2.1
  · intro F hf a b
    apply fc F _ a b
    rcases hf with hG|⟨k,hk⟩
    · exact Or.inl hG
    · subst F
      fin_cases k
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have pick(a₁ b₁ c₁:ℝ):originalSharpADMPotentialSlot (0:Fin 3) (a₁,b₁,c₁)=a₁:=rfl
    simpa only [na,pick,p,X,g,Ψ,w,k,Function.comp_apply] using pc (0:Fin 3)
  · have pick(a₁ b₁ c₁:ℝ):originalSharpADMPotentialSlot (1:Fin 3) (a₁,b₁,c₁)=b₁:=rfl
    simpa only [nb,pick,p,X,g,Ψ,w,k,Function.comp_apply] using pc (1:Fin 3)
  · have pick(a₁ b₁ c₁:ℝ):originalSharpADMPotentialSlot (2:Fin 3) (a₁,b₁,c₁)=c₁:=rfl
    simpa only [nt,pick,p,X,g,Ψ,w,k,Function.comp_apply] using pc (2:Fin 3)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_charged_roof_of_the_selected_final_section_carries_every_spatial_derivative_of_both_true_Maxwell_pairs_and_all_its_original_flux_and_shift_rows
