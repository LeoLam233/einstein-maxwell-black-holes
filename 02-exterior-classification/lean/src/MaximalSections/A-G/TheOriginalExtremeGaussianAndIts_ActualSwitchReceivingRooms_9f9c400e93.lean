import C30RTod5TheSameFixedExtremeCapKeepsItsPhysicalAngularPhaseAndHasATrueTimelikeOldVelocityOnTheWholeOriginalDeepCylinder
import C30RTod5TheSameFixedExtremeCapReadsItsNativeGaussianGramAndItsPhysicalDriftInEveryCompactOriginalReceivingRoomR2
import C30RTod5TheOneSignedOriginalAngularActionWritesItsTrueTimeColumnInAnyOneActualFixedCapAngleR3
import C30RTod5TheOriginalExtremeUnitRatioRoomPaysItsTruePhysicalDifferentialAndItsStrictUnscaledCorotatingTimeLeg

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


set_option maxHeartbeats 0 in
/-- All local inputs of the true extreme switch are read from the
same fixed actual original writer, density and cap: its positive
screen, exact signed angle time column, its second drift column,
and the scaled physical metric and differentiability. -/
theorem c30rTod5_every_actual_extreme_switch_receiving_room_reads_its_same_fixed_material_cap_and_full_original_compensated_tensor_before_the_cut
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[PreconnectedSpace ↥c.val][T2Space ↥c.val][CompactSpace ↥c.val]
    [Nonempty ↥c.val][SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)
    (period:∃a>0,∀y∈c.val,F a y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    :
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    let σ:=orientedStationaryTime up 1
    ∀ (A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧
        originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
      (Γ:↥c.val→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)
      (pde:ActualOriginalScreenSolenoidalDensity A Γ)(rm:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)
      (W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val),
    (∀i y:↥c.val,y∈(chartAt Ω i).source → chartAt Ω i y∈Metric.ball (chartAt Ω i i) (A i).d →
      mfderiv PC PC (chartAt Ω i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) (chartAt Ω i y)) →
    ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ → (∀y,Φ (y,0)=y) →
    (∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W) → (∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t)) →
    (∀s y,Γ (Φ (y,s))=Γ y) →
    (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
      (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w) →
    (∃a>0,∀y,Φ (y,a)=y) → OriginalActualCorotatingChargedGaussianMetric A Γ Φ →

    ∀ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val),
    X.Γ=Γ → X.γ=actualOriginalChargedTangentGramCLM A →
    (∀y,X.Y y=σ • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ)) →
    (∀y,X.W y=σ • W y) →
    ∀(i:↥c.val)(B:Set Ω),IsCompact B→B.Nonempty→B⊆ball ((chartAt Ω i) i) (A i).d →
      let e:=chartAt Ω i
      let g:=Γ∘e.symm
      let γ:=fun y:Ω=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
      let W₀:=chargedNativePhysicalDriftVector (A i).A g
      let J₀:=originalChargedScaledCorotatingEvent J i Γ Φ
      let f (y:Ω):Ω:=mfderiv PC PC e (e.symm y) (X.Y (e.symm y))
      let move(t:ℝ×Ω):Ω:=e (D.P.eval (σ*t.1) (e.symm t.2))
      (B⊆e.target) ∧ ContinuousOn g B ∧ ContinuousOn γ B ∧ (∀y∈B,0<g y) ∧
      (∀y∈B,∀u v,γ y u v=γ y v u) ∧ (∀y∈B,∀u,u≠0→0<γ y u u) ∧
      (∀y∈B,X.Γ (e.symm y)=g y ∧ c30rTod5LiteralAngularGramWrittenIn X.γ e y=γ y ∧
        (mfderiv PC PC e (e.symm y) (X.W (e.symm y)):Ω)=σ • W₀ y ∧
        HasFDerivAt move (fderiv ℝ move (0,y)) (0,y) ∧ fderiv ℝ move (0,y) (1,0)=f y) ∧
      ∃η>0,∃D₀>0,
        (∀r∈Ioo (0:ℝ) η,∀s:ℝ,s^2=1→∀t:ℝ,∀y∈B,
          let z:=c30rTod5CanonicalTravelSlots.symm (t,1,y)
          let raw:=restMassActualNativeSpacetimeTensorPull (J₀ r) H.g
          let frame:=c30rTod5OriginalExtremeCoframeLeg s (W₀ y)
          dist (fun a b:Ix4=>chartB raw z (frame (eAxis a)) (frame (eAxis b)))
            (c30rTod5NormalizedOriginalExtremeCapFourMatrix (g y) (γ y))≤D₀*r) ∧
        (∀r∈Ioo (0:ℝ) η,∀y∈B,MDifferentiableAt STModel STModel (J₀ r)
          (c30rTod5CanonicalTravelSlots.symm (0,1,y))):=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  intro J σ A owns Γ gs gp pde rm W Φ read flow zero integral add inv gram per actual
    X xΓ xγ xY xW i B BC BN KB e g γ W₀ J₀ f move
  have es:ContMDiffOn PC PC ∞ e e.source:=contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)
  have ei:ContMDiffOn PC PC ∞ e.symm e.target:=contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)
  have Bt:B⊆e.target:=fun _ h=>(A i).sub ((A i).ball (ball_subset_closedBall (KB h)))
  have gC:ContinuousOn g B:=gs.continuous.comp_continuousOn (e.continuousOn_symm.mono Bt)
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  have fields(β:Ω)(hβ:β∈B):X.Γ (e.symm β)=g β ∧
      c30rTod5LiteralAngularGramWrittenIn X.γ e β=γ β ∧
      (mfderiv PC PC e (e.symm β) (X.W (e.symm β)):Ω)=σ • W₀ β:=
    c30rTod5_the_same_fixed_extreme_cap_angular_screen_and_radial_drift_are_the_native_gaussian_coefficients_on_their_own_receiving_room
      A Γ W σ X xΓ xγ xW read i β (KB hβ)
  have γc:ContinuousOn γ B:=(((X.smooth e es ei).2.1).continuousOn.mono Bt).congr (fun x hx=>(fields x hx).2.1.symm)
  have sym(β:Ω)(hb:β∈B)(v w:Ω):γ β v w=γ β w v:=by
    rw [←(fields β hb).2.1]
    exact (X.positive (e.symm β)).2.1 _ _
  have pos(β:Ω)(hb:β∈B)(v:Ω)(vn:v≠0):0<γ β v v:=by
    have Bβ:=Bt hb
    let y:=e.symm β
    have ys:y∈e.source:=e.map_target Bβ
    have d:MDifferentiableAt PC PC e y:=(es.contMDiffAt (e.open_source.mem_nhds ys)).mdifferentiableAt (by simp)
    have l:MDifferentiableAt PC PC e.symm β:=(ei.contMDiffAt (e.open_target.mem_nhds Bβ)).mdifferentiableAt (by simp)
    have g₀:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 β] id:=(e.open_target.eventually_mem Bβ).mono (fun z h=>e.right_inv h)
    have z₀:(mfderiv PC PC (e∘e.symm:Ω→Ω) β v:Ω)=v:=
      (congrArg (fun L:Ω→L[ℝ]Ω=>L v) (g₀.mfderiv_eq (I:=PC) (I':=PC))).trans (by rw [mfderiv_id];rfl)
    have legs:=z₀.symm.trans (mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) β d l v)
    rw [←(fields β hb).2.1]
    apply (X.positive y).2.2
    intro z
    have zw:(mfderiv PC PC e.symm β v:Ω)=0:=z
    exact vn (legs.trans ((congrArg (fun f:Ω=>(mfderiv PC PC e y f:Ω)) zw).trans ((mfderiv PC PC e y).map_zero)))
  have moveRead:=c30rTod5_the_actual_original_signed_angle_action_pays_its_exact_physical_time_leg_in_its_own_receiving_chart
    X D.P σ ps xY e es ei
  refine ⟨Bt,gC,γc,fun y _=>gp (e.symm y),sym,pos,fun y hy=>⟨(fields y hy).1,(fields y hy).2.1,(fields y hy).2.2,moveRead y (Bt hy)⟩,?_⟩
  obtain ⟨η,ηp,D₀,dp,raw⟩:=
    c30rTod5_the_genuine_original_extreme_unit_ratio_has_the_full_compensated_gram_error_of_its_own_native_charged_cylinder
      R c up period T tp D ch u V N model A owns Γ gs gp pde rm W Φ read flow zero integral add inv gram per actual i B BC KB
  obtain ⟨q,hq,qm⟩:=BC.exists_isMinOn BN gC
  obtain ⟨w,wp,reg⟩:=
    c30rTod5_the_actual_compensated_extreme_room_pays_its_own_true_differential_and_the_actual_unscaled_negative_radius_time_leg
      H.g J Γ Φ i B W₀ γ η D₀ (g q) ηp dp (gp (e.symm q)) (fun y hy=>qm hy)
      (fun r hr y hy=>raw r hr 1 (by norm_num) 0 y hy)
  refine ⟨min η w,lt_min ηp wp,D₀,dp,?_,?_⟩
  · intro r hr s ss t y hy
    exact raw r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ s ss t y hy
  · intro r hr y hy
    exact (reg r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ y hy).1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_extreme_switch_receiving_room_reads_its_same_fixed_material_cap_and_full_original_compensated_tensor_before_the_cut
