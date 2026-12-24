import C30RTod5TheSameActualNormalizedExtremeEndOfTheNativeOldBookPaysItsWholeOriginalLogarithmicJacobiLapseTraceR4
import C30RTod5TheSameRegisteredExtremeCapAndAlreadyBoundedUncutOldSectionProduceTheWholeActualFixedAlphaHeightWithoutASeparateHeightChoiceR2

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
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The fixed-alpha roof used by the true zero-gravity trace is
generated from the same chosen genuinely solved old section and
its already proved power height. No extra transverse graph or
additional input for its derivatives is needed. -/
theorem c30rTod5_the_same_actually_registered_zero_gravity_end_and_its_uncut_old_maximal_section_pay_their_original_native_Jacobi_lapse_on_the_whole_end
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(one:N₀.a=1)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    {f:Q→ℝ}{k:OpenPartialHomeomorph Q V₃}
    (K:RestMassActualOneGraphNativeADMBook H τ N₀ f k)(tag:K.hasNativeWindows)(r₀:H.actualOutsideOpen)
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[T2Space ↥c.val][CompactSpace ↥c.val][Nonempty ↥c.val][PreconnectedSpace ↥c.val]
    [SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (up:Bool)(T:ℝ)(tp:0<T)(per:∀y∈c.val,P T y=y)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (e:OpenPartialHomeomorph Q (ℝ×↥c.val))(b l s₀ B:ℝ)
    (tar:e.target=Ioi b×ˢ(univ:Set ↥c.val))(write:ℝ→↥c.val→M)
    (zero:∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    let σ:=orientedStationaryTime up 1
    let S:=restMassActualOriginalGraphSection H τ N₀ f
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ→
    ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target→
    ContMDiff CutModel RModel ∞ f→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N₀ Qe 1 q (c30rNativeHeight H f q))→
    (∀q∈e.source,s₀≤(e q).1→|f q|≤B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    ∀ε>0,∃d:ℝ,∀q∈e.source,d<(e q).1→|K.N q|<ε:=by
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro J σ S A Γ W Φ material em fS sS law price space
  have m':=model
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ηp,originalFlight⟩:=m'
  have fly:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2):=by
    intro r rp v t
    have r₀:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ηp).trans rp.1,rp.2⟩
    have time:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
    have law: J r (v.1+σ*t,D.P.eval (σ*t) v.2)=H.flow.eval (orientedStationaryTime up (σ*t)) (J r v):=
      (originalFlight r r₀ v).2.1 (σ*t)
    rw [time] at law
    exact law.symm
  obtain ⟨l₀,ll,_,h,hS,read,inv⟩:=
    c30rTod5_the_already_solved_actual_old_extreme_section_owns_its_entire_true_fixed_alpha_height_and_both_exact_reads_without_any_prescribed_regraph
      N₀ Qe qa qb qψ R c D up T tp per ch u V N model cycles e b l s₀ B tar write zero f em fS price space A Γ W Φ material
  exact c30rTod5_the_same_original_degenerate_end_of_the_solved_old_maximal_graph_has_its_own_uniform_normalized_Jacobi_lapse_trace
    N₀ Qe one K tag r₀ R c up T tp ⟨T,tp,per⟩ D ch u V N model e b l₀ s₀ B η ηp
    tar write h (fun s hs=>zero s (lt_trans ll hs)) A Γ W Φ material fly fS sS law price hS read inv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actually_registered_zero_gravity_end_and_its_uncut_old_maximal_section_pay_their_original_native_Jacobi_lapse_on_the_whole_end
