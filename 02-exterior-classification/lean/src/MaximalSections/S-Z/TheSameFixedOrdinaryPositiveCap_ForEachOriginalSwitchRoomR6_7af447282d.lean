import C30RTod5TheOriginalOrdinaryGaussianFootScreenIsExactlyTheSameMeasuredAngularGramThatEntersItsPhysicalRindlerCapR4
import C30RTod5TheOriginalStationaryActionAndTheSamePhysicalCapAngleGiveItsLiteralJointDerivativeAndItsActualTimeGenerator

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- No separate metric or angle velocity is taken when comparing an
ordinary signed cap. The original Gaussian's time-zero angular Gram
and the generator of its original action are precisely the two
coefficients of the cap initially registered for that same chart. -/
theorem c30rTod5_every_actual_ordinary_positive_cap_receiving_room_gets_the_same_gaussian_foot_and_exact_signed_angular_time_derivative
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
    letI:=ch
    ∀ X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,
    let σ:=orientedStationaryTime up 1
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V →
    (∀y,X.Y y=σ • mfderiv RModel PC (fun s=>D.P.eval s y) 0 (1:ℝ))→
    ∀i:↥c.val,
      let e:=chartAt Ω i
      let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ e
      let J₀ (z:ℝ×ℝ×Ω):M:=J z.1 (z.2.1,e.symm z.2.2)
      let K:=actualSingleNullCollarRead
      ∃O:Set Ω,IsOpen O ∧ e i∈O ∧ O⊆e.target ∧ ∃δ>0,
        OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H J₀ κ T (orientedStationaryTime up T) δ O ∧
        ContDiffOn ℝ ∞ γ O ∧
        (∀z∈O,∀a b,γ z a b=γ z b a) ∧ (∀z∈O,∀a,a≠0→0<γ z a a) ∧
        (∀z:E,axisRead 1 z∈Ioo (0:ℝ) δ → (K z).2.2∈O →
          let g:=restMassActualNativeSpacetimeTensorPull (J₀∘K) H.g (gncActualRadialFoot z)
          positiveGaussianCoframeFoot κ (g 2 2) (g 2 3) (g 3 3)=
            c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (K z).2.2)) ∧
        ∀β∈e.target,
          let move(t:ℝ×Ω):Ω:=e (D.P.eval (σ*t.1) (e.symm t.2))
          HasFDerivAt move (fderiv ℝ move (0,β)) (0,β) ∧
            fderiv ℝ move (0,β) (1,0)=mfderiv PC PC e (e.symm β) (X.Y (e.symm β)):=by
  classical
  letI:=ch
  intro X σ J gY xY i e γ J₀ K
  obtain ⟨rooms,man,_,_,_,_,_,_,ps,vs,_,_,_,_,_⟩:=model
  letI:IsManifold PC ∞ ↥c.val:=man
  obtain ⟨O,openO,center,sub,δ,dp,arm,jets,_⟩:=rooms i
  have es:ContMDiffOn PC PC ∞ e e.source:=contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)
  have ei:ContMDiffOn PC PC ∞ e.symm e.target:=contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)
  have zero(z:ℝ×↥c.val):J 0 z=V z:=by
    let Q:=if up then H else H.horizonTimeReverse
    change Q.actualExpBase (V z,(0:ℝ) • N z)=V z
    rw [zero_smul]
    exact congrArg Prod.fst (Q.actualExpPhase_zero_launch (V z))
  have foot:=c30rTod5_the_same_actual_ordinary_gaussian_screen_reads_both_original_tangent_axes_of_its_measured_fixed_cap
    V J zero vs X gY i κ T (orientedStationaryTime up T) δ dp O sub arm jets
  refine ⟨O,openO,center,sub,δ,dp,arm,(X.smooth e es ei).2.1.mono sub,?_,?_,foot,?_⟩
  · intro β Hb a b
    exact (X.positive (e.symm β)).2.1 _ _
  · intro β Hb a A
    have Tβ:=sub Hb
    let y:=e.symm β
    have yS:y∈e.source:=e.map_target Tβ
    have q:MDifferentiableAt PC PC e.symm β:=(ei.contMDiffAt (e.open_target.mem_nhds Tβ)).mdifferentiableAt (by simp)
    have p:MDifferentiableAt PC PC e y:=(es.contMDiffAt (e.open_source.mem_nhds yS)).mdifferentiableAt (by simp)
    have fe:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 β] id:=
      (e.open_target.eventually_mem Tβ).mono (fun z h=>e.right_inv h)
    have inv:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) β p q a
    have fa:(mfderiv PC PC (e∘e.symm:Ω→Ω) β) a=a:=by
      have goal:=congrArg (fun L:Ω→L[ℝ]Ω=>L a) (fe.mfderiv_eq (I:=PC) (I':=PC))
      exact goal.trans (by rw [mfderiv_id];rfl)
    have idA:a=(mfderiv PC PC e y) ((mfderiv PC PC e.symm β) a):=fa.symm.trans inv
    apply (X.positive y).2.2
    intro z
    have z' : ((mfderiv PC PC e.symm β) a:Ω)=0:=z
    have e0 := (congrArg (fun v:Ω=>((mfderiv PC PC e y) v:Ω)) z').trans ((mfderiv PC PC e y).map_zero)
    exact A (idA.trans e0)
  · intro β Hb move
    let y:=e.symm β
    let P'(t:ℝ)(z:↥c.val):↥c.val:=D.P.eval (σ*t) z
    have zero':∀x,P' 0 x=x:=by intro x;change D.P.eval (σ*0) x=x;rw [mul_zero,D.P.zero]
    have ps':ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>P' z.1 z.2):=
      ps.comp (((contMDiff_const:ContMDiff (RModel.prod PC) RModel ∞ (fun _ : ℝ×↥c.val=>σ)).mul
        contMDiff_fst).prodMk contMDiff_snd)
    obtain ⟨md,leg,_⟩:=c30rTod5_the_actual_cap_angles_differentiate_the_true_stationary_action_with_exactly_the_original_time_column
      P' zero' ps' e es ei β Hb
    refine ⟨md,leg.trans ?_⟩
    have time:HasDerivAt (fun t:ℝ=>σ*t) σ 0:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul σ
    have py:MDifferentiableAt RModel PC (fun t:ℝ=>D.P.eval t y) ((fun t:ℝ=>σ*t) 0):=by
      change MDifferentiableAt RModel PC (fun t:ℝ=>D.P.eval t y) (σ*0)
      rw [mul_zero]
      exact (ps.comp (contMDiff_id.prodMk (contMDiff_const (c:=y)))).contMDiffAt.mdifferentiableAt (by simp)
    have pD:mfderiv RModel PC (fun t:ℝ=>P' t y) 0 (1:ℝ)=
        σ • mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0 (1:ℝ):=by
      have hcomp:=mfderiv_comp_apply (I:=RModel) (I':=RModel) (I'':=PC) 0 py time.differentiableAt.mdifferentiableAt (1:ℝ)
      have dt:(mfderiv RModel RModel (fun t:ℝ=>σ*t) 0 (1:ℝ):ℝ)=σ:=by
        rw [mfderiv_eq_fderiv,time.hasFDerivAt.fderiv]
        exact one_smul ℝ σ
      change (mfderiv RModel PC (fun t:ℝ=>P' t y) 0 (1:ℝ):Ω) =
        (mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) (σ*0)
          ((mfderiv RModel RModel (fun t:ℝ=>σ*t) 0 (1:ℝ)):ℝ):Ω) at hcomp
      have hop : (mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) (σ*0)
          ((mfderiv RModel RModel (fun t:ℝ=>σ*t) 0 (1:ℝ)):ℝ):Ω)=
          (mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0 σ:Ω):=by
        rw [dt,mul_zero]
      have sm : (mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0 σ:Ω)=
          σ • (mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0 (1:ℝ):Ω):=by
        let A : ℝ→L[ℝ]Ω:=mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0
        change A σ=σ • A 1
        have one : σ=σ • (1:ℝ):=by change σ=σ*1;exact (mul_one σ).symm
        exact (congrArg (fun s:ℝ=>A s) one).trans (A.map_smul σ (1:ℝ))
      exact hcomp.trans (hop.trans sm)
    change mfderiv PC PC e y (mfderiv RModel PC (fun t:ℝ=>P' t y) 0 (1:ℝ))=mfderiv PC PC e y (X.Y y)
    rw [pD,xY]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_ordinary_positive_cap_receiving_room_gets_the_same_gaussian_foot_and_exact_signed_angular_time_derivative
