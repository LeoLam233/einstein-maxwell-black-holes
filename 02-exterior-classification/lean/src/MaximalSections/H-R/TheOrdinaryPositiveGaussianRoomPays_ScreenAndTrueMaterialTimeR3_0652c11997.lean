import C30RTod5TheFixedNativeRindlerLimitPaysTheTimelikeActualInstalledNondegenerateSwitchOnBothSignedPagesAtEveryLateCut
import C30RTod5TheActualOrdinaryPositiveGaussianPeriodStepPaysBothItsUniformPhysicalGramAndItsTimeColumnWithEitherOrientation

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U J I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

/-- The actual ordinary Gaussian positive cap uses the exact zero
screen of its own material field. The full true normalized Gram
proves the required timelike phase for the actual interpolated
tensor in either signed radial page, before the late cut is chosen. -/
theorem c30rTod5_the_actual_ordinary_periodic_chart_at_its_own_signed_time_pays_the_uniform_installed_rindler_switch
    (X:ℝ×(ℝ×Ω)→M)(κ T ret σ δ:ℝ)(kp:0<κ)(tp:0<T)(dp:0<δ)(sg:σ^2=1)
    (O:Set Ω)(Oo:IsOpen O)(y₀:Ω)(yO:y₀∈O)
    (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T ret δ O)
    (γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(γC:ContinuousOn γ O)
    (γS:∀y∈O,∀u v,γ y u v=γ y v u)(γP:∀y∈O,∀u,u≠0 → 0<γ y u u)
    (screen:∀z:E,axisRead 1 z∈Ioo (0:ℝ) δ → (actualSingleNullCollarRead z).2.2∈O →
      let f:=restMassActualNativeSpacetimeTensorPull (X∘actualSingleNullCollarRead) H.g (gncActualRadialFoot z)
      positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3)=
      c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (actualSingleNullCollarRead z).2.2)):
    ∃d₀>0,∃η>0,∀ {K:Set (C30RBase H)}{d:K→ℝ}
      {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J Ω}
      {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}
      (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (P:C30RTod5OriginalAngularCapSeed R S₀),
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j) →
      ∀(old:Bool×C30RBase H)(terminal j:J)(p:Bool×C30RBase H)(x:ActualFillingDouble d)
        (q:Ω)(b dr sign:ℝ)(rad:ℝ→ℝ)(P₀:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)(V:E→M),
      let C:=A.closedWrittenDoubleCover.repackNative L
      let source:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let F:=P.producesIntrinsicCaps
      let i:=R.label j
      let ρ:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
      let z:=actualAxisRepack.symm (0,L (b,q))
      let a:=c30rTod5CanonicalTravelSlots.symm (Real.log (Real.sqrt (κ/2)*ρ)/κ,κ/2*ρ^2,q)
      let Y:=X∘actualSingleNullCollarRead
      let Z:=W.actualWholePhysicalFill old terminal
      x∈source.room (.switch j p) → q∈Metric.closedBall y₀ d₀ → ρ∈Ioo 0 η → y=L (b,q) →
      P.kind i=.nondegenerate → P.κ i=κ → P.timeUnits i=1 →
      P.Γ j (1,(L.symm y).2)=1 → P.γ j (1,(L.symm y).2)=γ q →
      sign^2=1 → dr⁻¹=sign*P.gapUnits i → rad b=ρ → HasDerivAt rad dr b →
      HasFDerivAt P₀ DP (0,q) → (∀ᶠ v in 𝓝 q,P₀ (0,v)=v) →
      DP (1,0)=F.drift j (1,y) →
      V=ᶠ[𝓝 z] (Y∘c30rTod5LiteralOrdinaryPositiveGaussianSwitchChart L κ σ rad P₀) →
      MDifferentiableAt STModel STModel Y a →
      source.G (.switch j p) 1 y=restMassActualNativeSpacetimeTensorPull V H.g z →
      let u:=actualAxisRepack.symm ((1:ℝ),L (0,-F.drift j (1,y)))
      actualFillingPair4 (Z.actualTensor 1 (.inr j) y) u u<0 :=by
  obtain ⟨D,Dp,DO,err⟩:=
    c30rTod5_each_true_positive_gaussian_angular_room_pays_the_native_gram_with_its_actual_period_step_and_independent_time_sign
      H X κ T ret σ δ kp tp dp sg O Oo y₀ yO field
  let B:=Metric.closedBall y₀ (D/2)
  have BB:B⊆Metric.ball y₀ D:=Metric.closedBall_subset_ball (half_lt_self Dp)
  have BO:B⊆O:=BB.trans (Metric.ball_subset_closedBall.trans DO)
  have mc:ContinuousOn (fun q=>c30rTod5NormalizedMixedRindlerFourMatrix κ (γ q)) B:=by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    have cc(a b:Ω):ContinuousOn (fun z=>γ z a b) B:=
      ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp ((ContinuousLinearMap.apply ℝ (Ω→L[ℝ]ℝ) a).continuous)).comp_continuousOn
        (γC.mono BO)
    fin_cases i <;> fin_cases j <;> simp [c30rTod5NormalizedMixedRindlerFourMatrix] <;> first | exact continuousOn_const | apply cc
  have inverse:∀q∈B,let g:=c30rTod5NormalizedMixedRindlerFourMatrix κ (γ q);g.det<0∧(g⁻¹) 0 0<0:=by
    intro q Q g
    obtain ⟨_,det,inv⟩:=c30rTod5_the_native_rindler_coframe_limit_has_negative_determinant_and_its_literal_inverse_clock
      κ kp (γ q) (γS q (BO Q)) (γP q (BO Q))
    exact ⟨det,inv.trans_lt (neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos kp)))⟩
  obtain ⟨ε,ep,sw⟩:=
    c30rTod5_the_literal_fixed_rindler_cap_pays_the_timelike_interpolation_on_both_original_signed_copies
      (H:=H) (τ:=τ) (I:=I) (J:=J) B (isCompact_closedBall y₀ (D/2)) κ γ (fun q h=>γS q (BO h)) mc inverse
  obtain ⟨w,wp,price⟩:=err ε ep
  let η:=min w (min 1 (δ/(κ+1)))
  have kP:0<κ+1:=by positivity
  refine ⟨D/2,half_pos Dp,η,lt_min wp (lt_min zero_lt_one (div_pos dp kP)),?_⟩
  intro K d A L R S₀ N Qe W P installed old terminal j p x q b dr sign rad P₀ DP V C source y F i ρ z a Y Z xs qb rp yr kind gk time root screenΓ s₂ drread rb rd pd pz rot eq xs' raw u
  have dr0:dr≠0:=by
    have S:sign≠0:=by intro S;rw [S] at s₂;norm_num at s₂
    have H:dr⁻¹≠0:=drread.symm ▸ mul_ne_zero S (P.gapUnitsPos i).ne'
    exact fun h=>H (by simp [h])
  have r1:ρ≤1:=rp.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have rd':ρ*(κ+1)<δ:=(lt_div_iff₀ kP).mp (rp.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ra:axisRead 1 a=κ/2*ρ^2:=rfl
  have qa:(actualSingleNullCollarRead a).2.2=q:=rfl
  have ri:axisRead 1 a∈Ioo (0:ℝ) δ:=by
    rw [ra]
    refine ⟨mul_pos (half_pos kp) (sq_pos_of_pos rp.1),?_⟩
    have square:ρ^2≤ρ:=by nlinarith only [mul_nonneg rp.1.le (sub_nonneg.mpr r1)]
    calc
      κ/2*ρ^2≤κ/2*ρ:=mul_le_mul_of_nonneg_left square (half_pos kp).le
      _≤ρ*(κ+1):=by nlinarith only [rp.1,mul_nonneg kp.le rp.1.le]
      _<δ:=rd'
  have center:(actualSingleNullCollarRead a).2.2∈Metric.ball y₀ D:=by rw [qa];exact BB qb
  have hd:ρ∈Ioo 0 w:=⟨rp.1,rp.2.trans_le (min_le_left _ _)⟩
  have fit:=price a ρ hd (by rw [ra];ring) center
  have fp:=screen a ri (by rw [qa];exact BO qb)
  rw [qa] at fp
  dsimp only at fit fp
  rw [fp] at fit
  have exactPrice:=c30rTod5_the_actual_positive_gaussian_signed_stationary_room_transfers_every_native_metric_entry_to_its_travel_frame
    H.g L κ σ ρ b dr kp rp.1 dr0 rad rb rd q P₀ DP pd pz Y V eq xs'
  refine sw N Qe W P installed old terminal j p x q xs qb rp.1 kind gk root screenΓ sign s₂ ?_
  intro ha hb hc
  have sk:P.kind (R.label j)=.nondegenerate:=kind
  have tu:P.timeUnits (R.label j)=1:=time
  have dr':dr⁻¹=sign*P.gapUnits (R.label j):=drread
  have sameFrame (a b c:ℝ)(A:a≠0)(B:b≠0)(C:c≠0)(m:Ω)
      (aa:a=ρ⁻¹)(bb:b=dr⁻¹)(cc:c=1)(mm:m=DP (1,0)):
      c30rTod5PhysicalCapTravelFrame L a b c A B C m=
        c30rTod5PhysicalCapTravelFrame L ρ⁻¹ dr⁻¹ 1 (inv_ne_zero rp.1.ne') (inv_ne_zero dr0) one_ne_zero (DP (1,0)):=by
    subst a b c m
    rfl
  let J₀:=c30rTod5PhysicalCapTravelFrame L _ _ _ ha hb hc (F.drift j (1,y))
  change dist ((actualChartJacobian J₀ (0:E)).transpose*source.G (.switch j p) 1 y*actualChartJacobian J₀ (0:E))
    (c30rTod5NormalizedMixedRindlerFourMatrix κ (γ q))<ε
  have mJ : J₀=c30rTod5PhysicalCapTravelFrame L ρ⁻¹ dr⁻¹ 1
      (inv_ne_zero rp.1.ne') (inv_ne_zero dr0) one_ne_zero (DP (1,0)):=
    sameFrame _ _ _ ha hb hc _ (by simp only [sk,tu,one_mul] <;> rfl) (by simpa only [sk] using dr'.symm)
      (by simp only [sk]) rot.symm
  rw [mJ,raw,exactPrice]
  exact fit
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_ordinary_periodic_chart_at_its_own_signed_time_pays_the_uniform_installed_rindler_switch
