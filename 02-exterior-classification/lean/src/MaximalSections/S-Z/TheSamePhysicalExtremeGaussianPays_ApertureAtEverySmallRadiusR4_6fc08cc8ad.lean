import C30RTod5TheSameExtremeSpacetimeAnnulusCanUseItsActualVariablePositiveDensityAsTheTrueReferenceRadiusR2
import C30RTod5TheSameChargedGaussianAngleCompactlyPaysItsExactDensityClockModelAndSpatialCoframeWithoutSelectingNewFieldsR4
import C30RTod5TheTrueAllTimeSixteenSlotLimitPaysOneCompactDensityClockPerturbationMarginInItsOwnGaussianAnnulusR2
import C30RTod5TheDensityClockSquareOnTheTrueScaledGaussianAnnulusPaysTheSameAbsoluteOriginalInversePrice
import C30RTod5TheOriginalDensityClockFrameOnTheRescaledAnnulusReadsTheFullPhysicalMetricOnItsActualSmallRadiusR2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => (ℝ×ℝ)
local notation "X" => SpaceTimeModel
local notation "N₀" => C30RTod5GaussianChartModel
local notation "PC" => 𝓘(ℝ,E)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace X M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- On the genuinely selected extreme end, the original inverse square
and the whole physical bilinear form have simultaneous all-time
estimates, on the true frame of its density-adjusted clock. -/
theorem c30rTod5_the_same_charged_physical_end_pays_its_actual_negative_inverse_and_full_spatial_frame_on_every_small_density_clock_annulus_in_its_own_rooms
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)(T:ℝ)(Tp:0<T)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace E ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
    letI:=ch
    letI : IsManifold PC ∞ ↥c.val:=model.2.1
    let Q:=if up then H else H.horizonTimeReverse
    let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ),
      ContMDiff PC RModel ∞ Γ→(∀y,0<Γ y)→OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
      (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
      (∀i y,y∈ball (chartAt E i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ∘(chartAt E i).symm) y= -1)→
    ∀(i:↥c.val)(σ:ℝ),σ^2=1→
    let e:=chartAt E i
    let g:=Γ ∘ e.symm
    let Y:=originalChargedGaussianAngularWriter j i
    let G:=restMassActualNativeSpacetimeTensorPull Y H.g
    ∃d>0,d<(A i).d ∧ ∃δ m K γabs:ℝ,0<δ ∧ 0<m ∧ 0≤K ∧ 0<γabs ∧
      ∀ y∈closedBall (e i) d,∀r∈Ioo (0:ℝ) δ,∀t:ℝ,
        let z:=originalChargedNativePhaseVector (t,r,y)
        let x:=r/g y
        let α:=fderiv ℝ g y
        let W:=chargedNativePhysicalDriftVector (A i).A g y
        let J₀:N₀→L[ℝ]X:=c30rTod5ReadActualNativeGaussianPhase.comp
          (c30rTod5ActualDensityClockGaussianFrame (g y) x σ α W)
        let J:N₀→L[ℝ]X:=(mfderiv STModel STModel Y z).comp J₀
        let B:N₀→L[ℝ]N₀→L[ℝ]ℝ:=(H.g (Y z)).bilinearComp J J
        y∈e.target ∧ ContDiffAt ℝ ∞ g y ∧ PhysicalRegularAt Y z ∧ x≤1 ∧ IsUnit (G z).det ∧
        x^2*c30rTod5ActualClockDualSquare (G z) (c30rTod5PhysicalDensityClockCovector (g y) r (α (1,0)) (α (0,1)))≤ -γabs ∧
        c30rTod5ActualClockDualSquare (G z) (c30rTod5PhysicalDensityClockCovector (g y) r (α (1,0)) (α (0,1)))<0 ∧
        ‖B‖≤K ∧ ∀w:ℝ×E,m*‖w‖^2≤B (0,w) (0,w) := by
  classical
  letI : ChartedSpace E ↥c.val:=ch
  letI : IsManifold PC ∞ ↥c.val:=model.2.1
  intro Q j A Γ gs gp normalized owns bal i σ σ₂ e g Y G
  have gS(y:E)(hy:y∈e.target):ContDiffAt ℝ ∞ g y:=
    contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt
      (e.open_target.mem_nhds hy)))
  have gC:ContinuousOn g e.target:=fun y hy=>(gS y hy).continuousAt.continuousWithinAt
  have gpos(y:E):0<g y:=gp _
  obtain ⟨d,dp,dA,η,ηp,η1,Gc,rate⟩:=
    c30rTod5_the_true_finite_ratio_window_admits_its_original_variable_density_radius_and_a_uniform_original_full_matrix_rate
      R c up T Tp D ch u V N model i (A i) (owns i).2 g gpos gC
  let L:=closedBall (e i) d
  have LC:IsCompact L:=isCompact_closedBall _ _
  have lc:e i∈L:=mem_closedBall_self dp.le
  have Lb:L⊆ball (e i) (A i).d:=closedBall_subset_ball dA
  have lO:L⊆(A i).O:=fun y hy=>(A i).ball (Metric.ball_subset_closedBall (Lb hy))
  have dom:L⊆e.target:=lO.trans (A i).sub
  obtain ⟨y₀,l₀,lower⟩:=LC.exists_isMinOn ⟨e i,lc⟩ (gC.mono dom)
  let a:=(A i).A
  let W:=chargedNativePhysicalDriftVector a g
  let α:=fderiv ℝ g
  let z₀:=fun (t:ℝ)(y:E)=>originalChargedNativePhaseVector (t,g y,y)
  let G₀:=fun y:E=>a.metric (z₀ 0 y)
  let Gε:=fun (ε t:ℝ)(y:E)=>actualCoordinatePull (actualNHDilation (ε*η)) G (z₀ t y)
  let τ:=fun y:E=>c30rTod5PhysicalDensityClockCovector (g y) (g y) (α y (1,0)) (α y (0,1))
  let J₀:=fun y:E=>c30rTod5ReadActualNativeGaussianPhase.comp
    (c30rTod5ActualDensityClockGaussianFrame (g y) 1 σ (α y) (W y))
  obtain ⟨B₀,C₀,m,K₀,_,C0,mp,K0,_,pair,modelprice,legs,space⟩:=
    c30rTod5_the_actual_normalized_charged_angle_pays_one_compact_density_clock_model_on_its_own_existing_original_angular_room
      A Γ gs gp normalized i L LC ⟨e i,lc⟩ Lb (owns i) σ σ₂ (fun y hy=>bal i y (Lb hy)) Gc
  obtain ⟨margin,marginp,ε₀,εp,ε1,physical⟩:=
    c30rTod5_the_same_compact_true_density_model_pays_one_uniform_all_time_temporal_and_spatial_perturbation_window
      L LC G₀ τ Gε pair modelprice rate J₀ C₀ m K₀ C0 mp legs space
  have δp:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
  let δ:=min (A i).δ (g y₀*(η*ε₀))
  have δpos:0<δ:=lt_min δp (mul_pos (gpos _) (mul_pos ηp εp))
  refine ⟨d,dp,dA,δ,m,K₀+m,margin,δpos,mp,add_nonneg K0 mp.le,marginp,?_⟩
  intro y hy r hr t z x aa ww Jn Jp B
  have xp:0<x:=div_pos hr.1 (gpos y)
  have xe:x<η*ε₀:=(div_lt_iff₀ (gpos y)).mpr
    ((hr.2.trans_le (min_le_right _ _)).trans_le (by
      rw [mul_comm (η*ε₀) (g y)]
      exact mul_le_mul_of_nonneg_right (lower hy) (mul_nonneg ηp.le εp.le)))
  have x1:x≤1:=by
    simpa only [one_mul] using (xe.trans_le (mul_le_mul η1 ε1 εp.le zero_le_one)).le
  let ε:=x/η
  have εr:ε∈Ioo (0:ℝ) ε₀:=⟨div_pos xp ηp,(div_lt_iff₀ ηp).mpr (by rwa [mul_comm ε₀ η])⟩
  have eq:ε*η=x:=div_mul_cancel₀ x ηp.ne'
  have rad:x*g y=r:=div_mul_cancel₀ r (gpos y).ne'
  have small:actualNHDilation x (z₀ (x*t) y)=z:=by
    rw [show z₀ (x*t) y=originalChargedNativePhaseVector (x*t,g y,y) from rfl,
      c30rTod5_the_same_native_phase_dilation_keeps_the_original_moving_angle_and_scales_the_true_time_and_radius,
      rad,inv_mul_cancel_left₀ xp.ne']
  obtain ⟨det,inv,Bp,sp⟩:=physical ε εr (x*t) y hy
  have det₀:(actualCoordinatePull (actualNHDilation x) G (z₀ (x*t) y)).det<0:=by simpa only [Gε,eq] using det
  have inv₀:c30rTod5ActualClockDualSquare (actualCoordinatePull (actualNHDilation x) G (z₀ (x*t) y)) (τ y)≤ -margin:=by
    simpa only [Gε,eq] using inv
  obtain ⟨realDet,realInv,realNeg⟩:=
    c30rTod5_the_original_gaussian_dilation_controls_the_literal_density_clock_inverse_square_not_an_auxiliary_time
      G (z₀ (x*t) y) x (g y) (g y) (α y (1,0)) (α y (0,1)) margin xp (gpos y) marginp det₀ inv₀
  rw [small] at realDet
  rw [small,rad] at realInv realNeg
  have mem:z∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
    have f:=c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read t r y
    have rZ:axisRead 1 z=r:=congrArg (fun v:N₀=>v.2.1) f
    have aZ:(axisRead 2 z,axisRead 3 z)=y:=congrArg (fun v:N₀=>v.2.2) f
    change axisRead 1 z∈Ioo (-(A i).δ) (A i).δ ∧
      axisRead 0 z∈(univ:Set ℝ) ∧ (axisRead 2 z,axisRead 3 z)∈(A i).O
    rw [rZ,aZ]
    exact ⟨⟨(neg_lt_zero.mpr δp).trans hr.1,hr.2.trans_le (min_le_left _ _)⟩,mem_univ _,lO hy⟩
  let Lp:= (chartB (fun _=>Gε ε (x*t) y) 0).bilinearComp (J₀ y) (J₀ y)
  have same:Lp=B:=by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change chartB (actualCoordinatePull (actualNHDilation (ε*η)) G) (z₀ (x*t) y) (J₀ y v) (J₀ y w)=B v w
    rw [eq]
    have h:=c30rTod5_the_actual_rescaled_native_annulus_metric_in_the_density_clock_frame_is_the_true_physical_small_radius_tensor
      H.g Y x xp (z₀ (x*t) y) (g y) 1 σ zero_lt_one (α y) (W y) v w
    dsimp only at h
    rw [small,mul_one] at h
    exact h
  exact ⟨dom hy,gS y (dom hy),(A i).physical z mem,x1,realDet,realInv,realNeg,same ▸ Bp,same ▸ sp⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_charged_physical_end_pays_its_actual_negative_inverse_and_full_spatial_frame_on_every_small_density_clock_annulus_in_its_own_rooms
