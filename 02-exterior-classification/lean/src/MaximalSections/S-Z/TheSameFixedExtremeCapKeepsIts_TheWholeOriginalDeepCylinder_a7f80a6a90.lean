import C30RTod5TheOriginalCompensatedExtremeGramHasAUniformTrueNegativeCorotatingTimeLegOnItsOwnCompactAngularRoomR3
import C30RTod5TheActualUnscaledExtremeTimeMinusDriftLegIsTheTrueVelocityOfItsOwnMovingAngularPathOnEitherOriginalPageR7
import C30RTod5TheTrueJointExtremeAngularPhaseCancelsTheFullStationaryMotionAndLeavesItsOwnPhysicalTravelDriftR2
import C30RTod5TheFixedExtremeCapUsesTheOriginalNormalizedDensityBothTrueDriftsAndTheSameChargedHorizonMetricR2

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
/-- The actual old circulating velocity of the extreme cap on its
unchanged original side is obtained from the same genuine Gaussian,
its own normalized density and drift, and one joint angular phase.
No smallness of the unscaled affine material time is used. -/
theorem c30rTod5_the_original_extreme_cylinder_with_its_same_fixed_cap_and_both_physical_drifts_pays_its_literal_old_travel_direction_at_every_deep_angle
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[PreconnectedSpace ↥c.val][T2Space ↥c.val][CompactSpace ↥c.val]
    [Nonempty ↥c.val][SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)
    (period:∃a>0,∀y∈c.val,F a y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ):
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
    (let P:=D.P.eval
     let Q:=fun (s:ℝ)(x:↥c.val)=>Φ (x,s)
     (∀s x,mfderiv PC PC (P s) x (W x)=W (P s x)) ∧
     (∀s t x,P s (Q t x)=Q t (P s x)) ∧
     ((∀s x,P s x=x ∧ Q s x=x) ∨ ∃(speed k:ℝ)(Z:ℝ→↥c.val→↥c.val),
       (0<speed ∨ 0<k) ∧ (∀s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀x,Z 0 x=x) ∧
       ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>Z z.1 z.2) ∧
       (∀t x u v,actualOriginalChargedTangentGramCLM A (Z t x) (mfderiv PC PC (Z t) x u) (mfderiv PC PC (Z t) x v)=actualOriginalChargedTangentGramCLM A x u v) ∧
       (∀t,(∀x,Z t x=x)↔∃n:ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
       (∀t x,P t x=Z (speed*t) x ∧ Q t x=Z (k*t) x) ∧
       ∀x,(mfderiv RModel PC (fun t=>P t x) 0 (1:ℝ):Ω)=speed • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ):Ω) ∧
         (mfderiv RModel PC (fun t=>Q t x) 0 (1:ℝ):Ω)=k • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ):Ω))) →
    (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))) →
    let E₀(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);J (Γ a*r) (t-1/r,a)
    (∃v>0,∀r∈Ioo (0:ℝ) v,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (D.P.eval (σ*t) y)) →
    ∃ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)
      (P:C30RTod5ActualCommonCapAngularPhase X),
      X.Γ=Γ ∧ X.γ=actualOriginalChargedTangentGramCLM A ∧
      (∀y,X.Y y=σ • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ)) ∧
      (∀y,X.W y=σ • W y) ∧
      (∀r t y,D.P.eval (σ*t) (P.action.eval (-(P.ang+r*P.drift)*t) y)=Φ (y,-(σ*r)*t)) ∧
      ∃ w>0,∀s>l,Real.exp (-s)<w→∀y,
        let r:=Real.exp (-s)
        let C (t:ℝ):M:=(N₀.product (t,e.symm (s,P.action.eval (-(P.ang+r*P.drift)*t) y))).val
        H.g (C 0) (velocity C 0) (velocity C 0)<0:=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  intro J σ A owns Γ gs gp pde rm W Φ read flow zero integral add inv gram per actual commun event E₀
  rintro ⟨v,vp,motion⟩
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun p:ℝ×↥c.val=>D.P.eval p.1 p.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  obtain ⟨X,hΓ,hγ,hy,hw⟩:=
    c30rTod5_the_actual_extreme_cap_coordinates_read_its_own_normalized_gamma_metric_and_both_signed_physical_drifts
      A owns Γ gs gp pde D.P ps W Φ flow zero integral up
  have w(y:↥c.val):X.W y=σ • mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ):=by
    have c0: (mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ):Ω)=W y:=by
      have h:=DFunLike.congr_fun (integral y 0).mfderiv (1:ℝ)
      change mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ)=(1:ℝ) • W (Φ (y,0)) at h
      rw [one_smul,zero y] at h
      exact h
    rw [hw,c0]
  obtain ⟨P,cancel⟩:=
    c30rTod5_the_same_joint_original_extreme_cap_phase_has_literal_stationary_cancellation_and_true_radial_corotation
      X D.P Φ σ hy w (by
        rcases commun.2.2 with h|⟨a,b,Z,_,sum,e₀,smooth,_,_,act,gen⟩
        · exact Or.inl h
        · exact Or.inr ⟨a,b,Z,sum,e₀,smooth,act,gen⟩)
  have ss:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have Z:∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=E₀ (Real.exp (-s)) 0 y:=by
    intro s hs y
    rw [event s hs]
    change J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))=
      J (Γ (Φ (y,-Real.log (Real.exp (-s))))*Real.exp (-s))
        (0-1/Real.exp (-s),Φ (y,-Real.log (Real.exp (-s))))
    have invr:1/Real.exp (-s)=Real.exp s:=by rw [Real.exp_neg,one_div,inv_inv]
    rw [Real.log_exp,neg_neg,inv,invr,zero_sub]
  let e₀(i:↥c.val):OpenPartialHomeomorph ↥c.val Ω:=chartAt Ω i
  let b(i:↥c.val):ℝ:=(A i).d/2
  have bp(i:↥c.val):0<b i:=half_pos (A i).positive.2
  let K(i:↥c.val):Set Ω:=closedBall (e₀ i i) (b i)
  have coverage(i:↥c.val):K i⊆ball (e₀ i i) (A i).d:=
    Metric.closedBall_subset_ball (half_lt_self (A i).positive.2)
  have KN(i:↥c.val):IsCompact (K i):=isCompact_closedBall _ _
  have KC(i:↥c.val):K i⊆(e₀ i).target:=fun _ h=>
    (A i).sub ((A i).ball (Metric.ball_subset_closedBall (coverage i h)))
  let w₀(i:↥c.val)(θ:Ω):Ω:=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (e₀ i).symm) θ
  let γ₀(i:↥c.val)(θ:Ω):Ω→L[ℝ]Ω→L[ℝ]ℝ:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection θ)
  have localPrice(i:↥c.val):∃a>0,∀r∈Ioo (0:ℝ) a,∀y∈(e₀ i).source,e₀ i y∈K i→
      let C (t:ℝ):M:=E₀ r (σ*t) (Φ (y,-(σ*r)*t))
      H.g (C 0) (velocity C 0) (velocity C 0)<0:=by
    have ne:(K i).Nonempty:=⟨e₀ i i,mem_closedBall_self (bp i).le⟩
    have sm:ContinuousOn (Γ ∘ (e₀ i).symm) (K i):=
      gs.continuous.comp_continuousOn ((e₀ i).symm.continuousOn.mono (KC i))
    obtain ⟨z,za,zm⟩:=(KN i).exists_isMinOn ne sm
    obtain ⟨d,dp,C,cp,raw⟩:=
      c30rTod5_the_genuine_original_extreme_unit_ratio_has_the_full_compensated_gram_error_of_its_own_native_charged_cylinder
        R c up period T tp D ch u V N model A owns Γ gs gp pde rm W Φ read flow zero integral add inv gram per actual
        i (K i) (KN i) (coverage i)
    obtain ⟨a,ap,safe⟩:=
      c30rTod5_the_unscaled_extreme_time_minus_actual_drift_leg_is_uniformly_strictly_timelike_in_its_own_original_compensated_room
        H.g J Γ Φ i (K i) (w₀ i) (γ₀ i) d C _ dp cp (gp ((e₀ i).symm z)) (fun θ h=>zm h)
        (fun ε he θ h=>raw ε he 1 (by norm_num) 0 θ h)
    refine ⟨a,ap,?_⟩
    intro r hr y ys yr C'
    have rW:(mfderiv PC PC (chartAt Ω i) y (W y):Ω)=w₀ i (e₀ i y):=
      read i y ys (coverage i yr)
    have price:=safe r hr (e₀ i y) yr
    have Q:=c30rTod5_the_actual_unscaled_extreme_timelike_line_is_the_velocity_of_its_true_corotating_path_in_each_original_time_orientation
      H.g J Γ Φ W zero integral i y ys r σ ss
    exact Q (by
      dsimp only at price ⊢
      rw [rW]
      exact price)
  choose a ap pay using localPrice
  let U(i:↥c.val):Set ↥c.val:=(e₀ i).source ∩ (e₀ i) ⁻¹' ball (e₀ i i) (b i)
  have Uo(i:↥c.val):IsOpen (U i):=(e₀ i).continuousOn.isOpen_inter_preimage (e₀ i).open_source isOpen_ball
  have Ui(i:↥c.val):i∈U i:=⟨mem_chart_source Ω i,mem_ball_self (bp i)⟩
  obtain ⟨F₀,covered⟩:=isCompact_univ.elim_finite_subcover U Uo (fun i _=>mem_iUnion.mpr ⟨i,Ui i⟩)
  have lower(s:Finset ↥c.val):∃ε>0,∀i∈s,ε≤a i:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi h=>
      obtain ⟨ε,εp,d⟩:=h
      refine ⟨min ε (a i),lt_min εp (ap i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl| hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (d j hj)
  obtain ⟨ε,εp,εa⟩:=lower F₀
  refine ⟨X,P,hΓ,hγ,hy,hw,cancel,min ε v,lt_min εp vp,?_⟩
  intro s sl sb y r C'
  have rp:0<r:=Real.exp_pos _
  have rv:r∈Ioo (0:ℝ) v:=⟨rp,sb.trans_le (min_le_right _ _)⟩
  have re:r∈Ioo (0:ℝ) ε:=⟨rp,sb.trans_le (min_le_left _ _)⟩
  have lr:l< -Real.log r:=by dsimp only [r];rw [Real.log_exp,neg_neg];exact sl
  have point:=c30rTod5_the_old_extreme_band_with_its_same_signed_cap_speeds_writes_the_true_corotating_path_in_the_original_stationary_product
    N₀ e E₀ σ l v D.P Φ X P motion Z cancel r rv lr
  have eq:C'=(fun t:ℝ=>E₀ r (σ*t) (Φ (y,-(σ*r)*t))):=by
    funext t
    have h:=point t y
    dsimp only [r] at h
    rw [Real.log_exp,neg_neg] at h
    exact h
  obtain ⟨i,hi,yi⟩:=mem_iUnion₂.mp (covered (mem_univ y))
  rw [eq]
  exact pay i r ⟨rp,re.2.trans_le (εa i hi)⟩ y yi.1 (ball_subset_closedBall yi.2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_extreme_cylinder_with_its_same_fixed_cap_and_both_physical_drifts_pays_its_literal_old_travel_direction_at_every_deep_angle
