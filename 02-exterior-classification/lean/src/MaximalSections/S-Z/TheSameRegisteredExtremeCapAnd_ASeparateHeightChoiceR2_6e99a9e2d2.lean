import C30RTod5TheSameActualOldExtremeAlphaRegraphRetainsItsOrbitAndBecomesUniformlySmallAtItsTrueRescaledRadiusR2
import C30RTod5TheSameSelectedOriginalExtremeCapBuildsTheFixedAlphaHeightOfItsActualOldOrSharpStationaryGraphWithoutExtraFlightFieldsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V₃" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The whole old fixed-alpha height is obtained from its own
uncut original solved section and already selected material packet.
The previously proved power bound of the same limit is enough
for the small physical scaled height on the complete end. -/
theorem c30rTod5_the_already_solved_actual_old_extreme_section_owns_its_entire_true_fixed_alpha_height_and_both_exact_reads_without_any_prescribed_regraph
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[Nonempty ↥c.val][CompactSpace ↥c.val][PreconnectedSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)(per:∀y∈c.val,P T y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (e:OpenPartialHomeomorph Q (ℝ×↥c.val))(b l s₀ B:ℝ)(tar:e.target=Ioi b×ˢ(univ:Set ↥c.val))
    (write:ℝ→↥c.val→M)(tz:∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y)
    (f:Q→ℝ):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    let σ:=orientedStationaryTime up 1
    let S:=restMassActualOriginalGraphSection H τ N₀ f
    ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target→
    ContMDiff CutModel RModel ∞ f→
    (∀q∈e.source,s₀≤(e q).1→|f q|≤B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)))→
    (∀q:Q,∀w:TangentSpace CutModel q,
      let v:=mfderiv CutModel STModel S q w
      0≤H.g (S q) v v)→
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ→
    ∃d₀:ℝ,l<d₀∧b<d₀∧∃h:ℝ×↥c.val→ℝ,
      ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi d₀×ˢ(univ:Set ↥c.val)) ∧
      (∀d>d₀,∀y:↥c.val,h (d,y)=σ*f (e.symm (d,D.P.eval (-h (d,y)) (Φ (y,-(Real.exp (-d)*h (d,y))))))) ∧
      (∀p∈e.target,d₀<p.1→
        h (p.1,Φ (D.P.eval (σ*f (e.symm p)) p.2,Real.exp (-p.1)*(σ*f (e.symm p))))=σ*f (e.symm p)):=by
  classical
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro J σ S es fs price sp A Γ W Φ complete
  obtain ⟨ε₀,ε₀p,small⟩:=
    c30rTod5_the_same_global_old_extreme_limit_has_uniformly_small_native_height_at_every_physical_ratio_on_its_whole_original_angular_body
      e b s₀ B tar f price 2 (by norm_num)
  let l₀:=max l (-Real.log ε₀)
  have tl:∀s>l₀,∀y,(N₀.product (0,e.symm (s,y))).val=write s y:=
    fun s sl=>tz s ((le_max_left _ _).trans_lt sl)
  obtain ⟨d₀,hl,hb,graph⟩:=
    c30rTod5_the_same_original_charged_cap_and_same_clock_pay_the_exact_whole_fixed_alpha_height_of_each_actual_spacelike_canonical_section
      N₀ Qe qa qb qψ R c D up T tp per ch u V N model cycles e l₀ b tar write tl es A Γ W Φ complete
  have cost(p:ℝ×↥c.val)(hp:p∈Ioi d₀×ˢ(univ:Set ↥c.val)):|Real.exp (-p.1)*f (e.symm p)|≤1:=by
    have r:Real.exp (-p.1)∈Ioo (0:ℝ) ε₀:=by
      refine ⟨Real.exp_pos _,?_⟩
      have a:-Real.log ε₀<p.1:=(le_max_right _ _).trans_lt (lt_trans hl hp.1)
      have b:=Real.exp_lt_exp.mpr (neg_lt_neg a)
      simpa only [neg_neg,Real.exp_log ε₀p] using b
    have p:=small (Real.exp (-p.1)) r 1 (by norm_num) p.2
    simpa only [mul_one,Real.log_exp,neg_neg,show (2:ℝ)/2=1 by norm_num] using p.2.2
  obtain ⟨h,hs,_,fwd,back⟩:=graph 1 (by norm_num) f 1 zero_le_one fs cost (fun p hp v=>by
    rw [c30rSharpIdentityAtOriginalParameter Qe]
    exact sp (e.symm p) v)
  refine ⟨d₀,(le_max_left _ _).trans_lt hl,hb,h,hs,?_,?_⟩
  · intro d hd y
    exact (back (show (d,y)∈Ioi d₀×ˢ(univ:Set ↥c.val) from ⟨hd,mem_univ _⟩)).symm
  · intro p _ hd
    exact fwd (show p∈Ioi d₀×ˢ(univ:Set ↥c.val) from ⟨hd,mem_univ _⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_already_solved_actual_old_extreme_section_owns_its_entire_true_fixed_alpha_height_and_both_exact_reads_without_any_prescribed_regraph
