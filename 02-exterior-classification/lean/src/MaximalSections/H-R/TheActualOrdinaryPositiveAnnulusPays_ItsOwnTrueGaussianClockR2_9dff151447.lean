import C30RTod5TheOrdinaryPositiveGaussianRoomPaysItsOwnUniformInstalledSwitchWithItsExactZeroScreenAndTrueMaterialTimeR3
import C30RTod5TheActualSignedOrdinaryPositiveSwitchReadsTheOriginalStationaryProductAsTheSameGaussianEventOnItsWholeOpenGerm
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {J:I→Type*}

/-- The ordinary positive case of an actual physical transition:
the signed radial inverse, true stationary product and original
Gaussian room give the raw metric without an independent input.
The physical time sign is not the signed periodic return time. -/
theorem c30rTod5_the_actual_ordinary_positive_physical_annulus_pays_its_same_installed_timelike_direction
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)](k:Y j.1)
    (J₀:ℝ→ℝ×Y j.1→M)(κ T ret σ δ η l:ℝ)(kp:0<κ)(tp:0<T)(dp:0<δ)(ηp:0<η)(σg:σ^2=1)
    (P:StationaryFlow (Y j.1))(PC:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀p:ℝ×Y j.1,∀t:ℝ,
      H.flow.eval t (J₀ r p)=J₀ r (p.1+σ*t,P.eval (σ*t) p.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=
      J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (O:Set Ω)(Oo:IsOpen O)(center:(chartAt Ω k) k∈O)(ot:O⊆(chartAt Ω k).target)
    (X:ℝ×ℝ×Ω→M)(xe:∀v,X v=J₀ v.1 (v.2.1,(chartAt Ω k).symm v.2.2))
    (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T ret δ O)
    (γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(γc:ContinuousOn γ O)
    (γs:∀y∈O,∀u v,γ y u v=γ y v u)(γp:∀y∈O,∀u,u≠0→0<γ y u u)
    (screen:∀z:E,axisRead 1 z∈Ioo (0:ℝ) δ → (actualSingleNullCollarRead z).2.2∈O →
      let f:=restMassActualNativeSpacetimeTensorPull (X∘actualSingleNullCollarRead) H.g (gncActualRadialFoot z)
      positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3)=
      c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (actualSingleNullCollarRead z).2.2))
    (angleInv:∀u∈(chartAt Ω k).target,(θ j.1 j.2).symm u=(chartAt Ω k).symm u):
    ∃d₀>0,∃width>0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
      (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (F:C30RTod5OriginalAngularCapSeed R S₀),
      let K:=c30rTod5SameOriginalCut e c
      let d:=D.radius∘(Subtype.val:K→Q)
      let C:=A.closedWrittenDoubleCover.repackNative L
      let ε:=c30rTod5OriginalRatioScale false (c j.1)
      (letI:=H.actualOrbitChartedSpace; ∀ z q,q∈(A.core z).source →
        q.val∈(extChartAt CutModel z).source ∧ L (A.core z q)=(extChartAt CutModel z) q.val) →
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) →
      (∀j q,q∈(A.terminal j).source → ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) →
      (∀ j,W.model j=F.producesIntrinsicCaps.writtenModel j) →
      ∀g:ℝ,0<g → ε<width → (∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1)))) →
      ∀(old:Bool×Q)(terminal:Σ i,J i)(u:Bool×Q)(x:ActualFillingDouble d)(q:Y j.1),
      let source:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let b:=(L.symm y).1
      let β:=(chartAt Ω k) q
      let i:=R.label j
      let angle(t:ℝ×Ω):Ω:=(chartAt Ω k) (P.eval (σ*t.1) ((chartAt Ω k).symm t.2))

      q∈(chartAt Ω k).source → β∈closedBall ((chartAt Ω k) k) d₀ →
      x∈source.room (.switch j u) → (L.symm y).2=β →
      g*(ε/4)≤|b| → |b|≤g*(3*ε/4) →
      F.kind i=.nondegenerate → F.κ i=κ → F.timeUnits i=1 → F.gapUnits i=g → F.scale i=ε →
      F.Γ j (1,(L.symm y).2)=1 → F.γ j (1,(L.symm y).2)=γ β →
      ∀DP:(ℝ×Ω)→L[ℝ]Ω,HasFDerivAt angle DP (0,β) →
      DP (1,0)=F.producesIntrinsicCaps.drift j (1,y) →
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) v v<0:=by
  obtain ⟨dSafe,dp',w,wp,pay⟩:=
    c30rTod5_the_actual_ordinary_periodic_chart_at_its_own_signed_time_pays_the_uniform_installed_rindler_switch
      (H:=H) (τ:=τ) (I:=I) (J:=Σ i,J i) X κ T ret σ δ kp tp dp σg O Oo
      ((chartAt Ω k) k) center field γ γc γs γp screen
  obtain ⟨a,ap,aO⟩:=Metric.isOpen_iff.mp Oo _ center
  let D₀:=min dSafe (a/2)
  let width:=min (min w (Real.exp (-l))) (min 1 (min δ η/(κ+1)))
  have qκ:0<κ+1:=by positivity
  have wx:0<width:=lt_min (lt_min wp (Real.exp_pos _))
    (lt_min zero_lt_one (div_pos (lt_min dp ηp) qκ))
  refine ⟨D₀,lt_min dp' (half_pos ap),width,wx,?_⟩
  intro c p φ D L A R S₀ W F K d C ε native dom read install g gp εwidth shape old terminal u x q source y b β i angle qs qb xs βread lo hi kind kp' time gap scale Γread γread DP ps shift v
  have wd:ε<w:=εwidth.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ld:ε<Real.exp (-l):=εwidth.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have eo:ε<1:=εwidth.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have em:ε*(κ+1)<min δ η:=(lt_div_iff₀ qκ).mp (εwidth.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have bD:β∈closedBall ((chartAt Ω k) k) dSafe:=(Metric.closedBall_subset_closedBall (min_le_left _ _)) qb
  have bO:β∈O:=aO ((Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self ap))) qb)
  have εp:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
  let rad:=c30rTod5NativeSignedAffineRadius false ε g
  let sgn:ℝ:=if b<0 then -1 else 1
  let dr:=sgn/g
  let r:=rad b
  obtain ⟨rl,ru,d0,_,round,rd,_⟩:=
    c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative
      false ε g b εp gp lo hi
  have rp:0<r:=(half_pos εp).trans_le rl
  have s₂:sgn^2=1:=by unfold sgn;split <;> norm_num
  have s0:sgn≠0:=by unfold sgn;split <;> norm_num
  have dr':dr⁻¹=sgn*F.gapUnits i:=by
    have sI:sgn⁻¹=sgn:=by unfold sgn;split <;> norm_num
    rw [gap,show dr=sgn/g from rfl,inv_div,div_eq_mul_inv,sI,mul_comm]
  have rr:c30rTod5ActualRoundedRadiusOfExistingCap F j y=r:=by
    change (match F.kind i with
      | .asymptoticallyFlat=>c30rTod5TrueOuterRadius (F.scale i) (3*F.scale i-|b/F.gapUnits i|)
      | _=>c30rTod5PhysicalSignedEndRadius (F.scale i) (b/F.gapUnits i))=r
    rw [kind,scale,gap]
    exact round

  let z:=actualAxisRepack.symm (0,L (b,β))
  have yr:y=L (b,β):=by
    have readSlots:L.symm y=(b,β):=Prod.ext rfl βread
    rw [←readSlots,L.apply_symm_apply]
  have zs:x∈(C.chart (.inr j)).source:=source.atHome (.switch j u) xs
  have yT:y∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source zs
  have zo:x∈(C.chart (.inl u)).source:=(R.physicalRoom_old old (.switch j u) (by trivial)) xs
  let q₀:=c30rTod5TrueOriginalOrbitReaderOfSignedRoom C (.inr j)
  let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C (.inr j)
  have raw:source.G (.switch j u) 1 y=restMassActualNativeSpacetimeTensorPull V H.g z:=by
    have p₀: z=actualAxisRepack.symm (0,y):=congrArg (fun y=>actualAxisRepack.symm (0,y)) yr.symm
    rw [p₀]
    exact (c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer
      N Qe A L native (.inr j) u.1 u.2 x zs zo).2

  have bθ:β∈(chartAt Ω k).target:=ot bO
  have pθ:∀ᶠ a in 𝓝 β,angle (0,a)=a:=by
    filter_upwards [(chartAt Ω k).open_target.mem_nhds bθ] with a ha
    change (chartAt Ω k) (P.eval (σ*0) ((chartAt Ω k).symm a))=a
    rw [mul_zero,P.zero,(chartAt Ω k).right_inv ha]
  have small:κ/2*r^2<min δ η:=by
    have r₁:r≤1:=ru.trans eo.le
    have hj:r^2≤r:=by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr r₁)]
    calc
      κ/2*r^2 ≤ κ/2*r:=mul_le_mul_of_nonneg_left hj (half_pos kp).le
      _≤r*(κ+1):=by nlinarith only [rp,mul_nonneg kp.le rp.le]
      _≤ε*(κ+1):=mul_le_mul_of_nonneg_right ru qκ.le
      _<min δ η:=em
  have lR:l < -Real.log r:=by
    have h:Real.log r<Real.log (Real.exp (-l)):=
      (Real.log_lt_log_iff rp (Real.exp_pos _)).mpr (ru.trans_lt ld)
    rw [Real.log_exp] at h
    linarith only [h]
  let S':=c30rTod5AbsoluteStationarySignedTravelSlots L
  have absz:actualAxisRepack z=(0,y):=by
    have Pz:z=actualAxisRepack.symm (0,y):=congrArg (fun y=>actualAxisRepack.symm (0,y)) yr.symm
    rw [Pz,ContinuousLinearEquiv.apply_symm_apply]
  have hT:∀ᶠ z':E in 𝓝 z,(actualAxisRepack z').2∈(C.chart (.inr j)).target:=
    (continuous_snd.comp actualAxisRepack.continuous).continuousAt
      ((C.chart (.inr j)).open_target.mem_nhds (show (actualAxisRepack z).2∈_ by rw [absz];exact yT))
  have tθ:∀ᶠ z':E in 𝓝 z,(S' z').2.2∈(chartAt Ω k).target:=by
    have t:(S' z).2.2=β:=by
      change (L.symm (actualAxisRepack z).2).2=_
      rw [absz]
      exact βread
    exact ((continuous_snd.comp (continuous_snd.comp S'.continuous)).continuousAt :
      ContinuousAt (fun w:E=>(S' w).2.2) z)
      ((chartAt Ω k).open_target.mem_nhds (show (S' z).2.2∈(chartAt Ω k).target by rw [t];exact bθ))
  have qr:∀ᶠ z':E in 𝓝 z,
      q₀ (actualAxisRepack z').2=(e j.1).symm (-Real.log (rad (S' z').2.1),(chartAt Ω k).symm (S' z').2.2):=by
    filter_upwards [hT,tθ] with z' h hθ
    have J:=c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
      e c p θ D L A dom read j g gp shape (actualAxisRepack z').2 h
    have e0:=J.2.2.2.2.2.1
    change q₀ (actualAxisRepack z').2=(e j.1).symm
      (-Real.log (rad (S' z').2.1),(chartAt Ω k).symm (S' z').2.2)
    rw [←angleInv _ hθ]
    exact e0.symm

  have realEq:=c30rTod5_each_actual_ordinary_positive_switch_stationary_product_is_its_own_gaussian_writer_on_the_whole_positive_germ
    N (e j.1) J₀ P PC κ σ l η kp flight event k L rad q₀ b q qs r rfl rd.continuousAt rp
    (small.trans_le (min_le_right _ _)) lR qr
  let Y₀:=X∘actualSingleNullCollarRead
  have xe':Y₀=(fun w:E=>J₀ (w 1) (w 0,(chartAt Ω k).symm (w 2,w 3))):=by
    funext w
    exact xe (actualSingleNullCollarRead w)
  have eq:V=ᶠ[𝓝 z] (Y₀∘c30rTod5LiteralOrdinaryPositiveGaussianSwitchChart L κ σ rad angle):=by
    rw [xe']
    exact realEq
  let a₀:=c30rTod5CanonicalTravelSlots.symm (Real.log (Real.sqrt (κ/2)*r)/κ,κ/2*r^2,β)
  have sa:a₀∈actualSingleNullCollarRead ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)):=by
    change (κ/2*r^2,(Real.log (Real.sqrt (κ/2)*r)/κ,β))∈(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
    exact ⟨⟨(neg_lt_zero.mpr dp).trans (mul_pos (half_pos kp) (sq_pos_of_pos rp)),small.trans_le (min_le_left _ _)⟩,mem_univ _,bO⟩
  have xd:MDifferentiableAt STModel STModel Y₀ a₀:=
    ((field.1.2.2.2.1 a₀ sa).1.1).mdifferentiableAt (by simp)
  exact pay N Qe W F install old terminal j u x β b dr sgn rad angle DP V xs bD
    (rr.symm ▸ (show r∈Ioo (0:ℝ) w from ⟨rp,ru.trans_lt wd⟩)) yr kind kp' time Γread γread s₂ dr' rr.symm rd ps pθ shift eq
    (rr.symm ▸ xd) raw
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_ordinary_positive_physical_annulus_pays_its_same_installed_timelike_direction
