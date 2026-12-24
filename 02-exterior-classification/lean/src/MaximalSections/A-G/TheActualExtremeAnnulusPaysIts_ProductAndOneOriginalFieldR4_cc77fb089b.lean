import C30RTod5TheOriginalExtremeUnitRatioErrorPaysTheActualInstalledCylindricalSwitchOnEitherPhysicalPageR3
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm
import C30RTod5TheSameActualExtremeClockReadsTheWholeSignedSwitchSpacetimeThroughItsLiteralOriginalScaledCorotatingWriterR2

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

/-- The limiting angular metric, its normalized density and the
physical drift are those of the same charged cylinder. On the
actual two signed cutoff pages the raw metric is produced by the
stationary reader and is not additional switch data. -/
theorem c30rTod5_the_actual_charged_extreme_annulus_pays_its_true_installed_timelike_direction_with_its_same_original_roster
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)](k:Y j.1)
    (E₀:ℝ→ℝ→Y j.1→M)(X:ℝ→E→M)(σ η l:ℝ)(ηp:0<η)(σg:σ^2=1)
    (P:StationaryFlow (Y j.1))(PC:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (P.eval (σ*t) y))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=E₀ (Real.exp (-s)) 0 y)
    (xe:∀ε t r q,X ε (c30rTod5CanonicalTravelSlots.symm (t,r,q))=
      E₀ (ε*r) (t/ε) ((chartAt Ω k).symm q))
    (B:Set Ω)(BC:IsCompact B)(Bt:B⊆(chartAt Ω k).target)
    (Γ:Ω→ℝ)(γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(W₀:Ω→Ω)
    (Γc:ContinuousOn Γ B)(γc:ContinuousOn γ B)(Γp:∀y∈B,0<Γ y)
    (γs:∀y∈B,∀u v,γ y u v=γ y v u)(γp:∀y∈B,∀u,u≠0→0<γ y u u)
    (η₀ C₀:ℝ)(hw:0<η₀)(hc:0<C₀)
    (price:∀r∈Ioo (0:ℝ) η₀,∀ε:ℝ,ε^2=1→∀a∈B,
      let z:=c30rTod5CanonicalTravelSlots.symm (0,1,a)
      let g:=restMassActualNativeSpacetimeTensorPull (X r) H.g
      let L:=c30rTod5OriginalExtremeCoframeLeg ε (W₀ a)
      dist (fun i j:Ix4=>chartB g z (L (eAxis i)) (L (eAxis j)))
        (c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ a) (γ a))≤C₀*r)
    (regular:∀r∈Ioo (0:ℝ) η₀,∀a∈B,MDifferentiableAt STModel STModel (X r)
      (c30rTod5CanonicalTravelSlots.symm (0,1,a)))
    (angleInv:∀u∈(chartAt Ω k).target,(θ j.1 j.2).symm u=(chartAt Ω k).symm u):
    ∃width>0,∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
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

      q∈(chartAt Ω k).source → β∈B →
      x∈source.room (.switch j u) → (L.symm y).2=β →
      g*(ε/4)≤|b| → |b|≤g*(3*ε/4) →
      F.kind i=.degenerate → F.timeUnits i=1 → F.gapUnits i=g → F.scale i=ε →
      F.Γ j (1,(L.symm y).2)=Γ β → F.γ j (1,(L.symm y).2)=γ β →
      ∀DP:(ℝ×Ω)→L[ℝ]Ω,HasFDerivAt angle DP (0,β) →
      DP (1,0)+(σ*c30rTod5ActualRoundedRadiusOfExistingCap F j y) • W₀ β=F.producesIntrinsicCaps.drift j (1,y) →
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) v v<0:=by
  obtain ⟨w,wp,pay⟩:=c30rTod5_the_actual_extreme_switch_from_the_same_original_unit_ratio_estimate_uses_one_positive_precut_width
    (H:=H) (τ:=τ) (I:=I) (J:=Σ i,J i) B BC Γ γ Γc γc Γp γs γp X W₀ η₀ C₀ hw hc price
  let width:=min (min w η₀) (min η (Real.exp (-l)))
  refine ⟨width,lt_min (lt_min wp hw) (lt_min ηp (Real.exp_pos _)),?_⟩
  intro c p φ D L A R S₀ W F K d C ε native dom read install g gp εwidth shape old terminal u x q source y b β i angle qs qb xs βread lo hi kind time gap scale Γread γread DP ps shift v
  have wd:ε<w:=εwidth.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have gd:ε<η₀:=εwidth.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ed:ε<η:=εwidth.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ld:ε<Real.exp (-l):=εwidth.trans_le ((min_le_right _ _).trans (min_le_right _ _))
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

  have bθ:β∈(chartAt Ω k).target:=Bt qb
  have pθ:∀ᶠ a in 𝓝 β,angle (0,a)=a:=by
    filter_upwards [(chartAt Ω k).open_target.mem_nhds bθ] with a ha
    change (chartAt Ω k) (P.eval (σ*0) ((chartAt Ω k).symm a))=a
    rw [mul_zero,P.zero,(chartAt Ω k).right_inv ha]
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

  have S₀:S' z=(0,(b,β)):=by
    change ((actualAxisRepack z).1,L.symm (actualAxisRepack z).2)=_
    rw [show z=actualAxisRepack.symm (0,L (b,β)) from rfl,
      ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  let cl(w:E):ℝ:=rad (S' w).2.1
  let a(w:E):Y j.1:=P.eval (σ*(S' w).1) ((chartAt Ω k).symm (S' w).2.2)
  have r0:cl z=r:=by change rad (S' z).2.1=_;rw [S₀] <;> rfl
  have a0:a z=q:=by change P.eval (σ*(S' z).1) ((chartAt Ω k).symm (S' z).2.2)=_;rw [S₀];simp [β,P.zero,(chartAt Ω k).left_inv qs]
  have rC:ContinuousAt rad ((S' z).2.1):=by rw [S₀];exact rd.continuousAt
  have rCont:ContinuousAt (fun w:E=>(S' w).2.1) z:=
    (continuous_fst.comp (continuous_snd.comp S'.continuous)).continuousAt
  have rc:ContinuousAt cl z:=ContinuousAt.comp (g:=rad) (f:=fun w:E=>(S' w).2.1) rC rCont
  have ac:ContinuousAt a z:=by
    have s:(S' z).2.2∈(chartAt Ω k).target:=by rw [S₀];exact bθ
    let arg : E→ℝ×Y j.1 := fun w => (σ*(S' w).1,(chartAt Ω k).symm (S' w).2.2)
    have t:ContinuousAt (fun w:E=>(S' w).1) z:=(continuous_fst.comp S'.continuous).continuousAt
    have v:ContinuousAt (fun w:E=>(S' w).2.2) z:=
      (continuous_snd.comp (continuous_snd.comp S'.continuous)).continuousAt
    have u:ContinuousAt (fun w:E=>(chartAt Ω k).symm (S' w).2.2) z:=
      ContinuousAt.comp (g:=(chartAt Ω k).symm) (f:=fun w:E=>(S' w).2.2)
        ((chartAt Ω k).continuousAt_symm s) v
    have qc:ContinuousAt arg z:=(continuousAt_const.mul t).prodMk u
    change ContinuousAt ((fun z:ℝ×Y j.1=>P.eval z.1 z.2)∘arg) z
    exact PC.continuousAt.comp qc
  have eq:V=ᶠ[𝓝 z] (X r∘c30rTod5LiteralExtremeSwitchScaledChart L σ r rad angle):=by
    have lq:cl z∈Ioo 0 (min η (Real.exp (-l))):=by
      rw [r0]
      exact ⟨rp,lt_min (ru.trans_lt ed) (ru.trans_lt ld)⟩
    have sq:a z∈(chartAt Ω k).source:=a0.symm ▸ qs
    filter_upwards [qr,rc (isOpen_Ioo.mem_nhds lq),ac ((chartAt Ω k).open_source.mem_nhds sq)] with h hq hr ha
    have pv:0<cl h:=hr.1
    have deep:l< -Real.log (cl h):=by
      have h₀:Real.log (cl h)<Real.log (Real.exp (-l)):=
        (Real.log_lt_log_iff pv (Real.exp_pos _)).mpr (hr.2.trans_le (min_le_right _ _))
      rw [Real.log_exp] at h₀
      linarith only [h₀]
    have ev:=event (-Real.log (cl h)) deep ((chartAt Ω k).symm (S' h).2.2)
    rw [neg_neg,Real.exp_log pv] at ev
    change (N.product ((S' h).1,q₀ (actualAxisRepack h).2)).val=
      X r (c30rTod5CanonicalTravelSlots.symm (σ*r*(S' h).1,cl h/r,(chartAt Ω k) (a h)))
    have hm:r*(cl h/r)=cl h:=by field_simp [rp.ne']
    have ht:σ*r*(S' h).1/r=σ*(S' h).1:=by field_simp [rp.ne'] <;> ring
    rw [xe,hm,ht,hq,N.flow,ev,flight (cl h) ⟨pv,hr.2.trans_le (min_le_left _ _)⟩,
      (chartAt Ω k).left_inv ha]
  have rt:r∈Ioo (0:ℝ) η₀:=⟨rp,ru.trans_lt gd⟩
  exact pay N Qe W F install old terminal j u x β b dr sgn σ rad angle DP V xs qb
    (rr.symm ▸ (show r∈Ioo (0:ℝ) w from ⟨rp,ru.trans_lt wd⟩)) yr kind time Γread γread s₂ σg dr' rr.symm rd ps pθ shift
    (rr.symm ▸ eq) (rr.symm ▸ regular r rt β qb) raw
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_charged_extreme_annulus_pays_its_true_installed_timelike_direction_with_its_same_original_roster
