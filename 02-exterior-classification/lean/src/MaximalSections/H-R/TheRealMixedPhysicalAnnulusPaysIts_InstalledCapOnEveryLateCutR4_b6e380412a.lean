import C30RTod5TheUniformOriginalMixedNormalAtlasPaysTheActualInstalledSwitchAlongTheSamePhysicalAngularPhaseR6
import C30RTod5TheLiteralPositiveNormalSpacetimeTransitionIsAGermOfEveryActualSignedRindlerSwitchWithItsOwnOriginalOrbitReadR2
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds Metric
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

/-- One real mixed material angle subroom fixes how far the physical
annulus must be cut. On either signed page the constructed switch
uses its own true radius, stationary event, and raw metric. The
only field comparison is the verified physical normal limit of
this very angular room. -/
theorem c30rTod5_the_actual_mixed_physical_annulus_supplies_the_own_installed_timelike_phase_on_every_late_signed_copy
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (j:Σ i,J i){Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜZ)
    (G:Ω×Z→M)(κ η l:ℝ)(kp:0<κ)(ηp:0<η)
    (P:StationaryFlow (Y j.1))(PC:Continuous (fun z:ℝ×Y j.1=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (event:∀s>l,∀y:Y j.1,(N.product (0,(e j.1).symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (B:∀z:Z,OriginalCountedPhysicalRindlerPatch H G κ z)(k:Z)
    (E₀:Set Z)(EC:IsCompact E₀)(Em:E₀⊆(B k).near)
    (dθ:∀q∈E₀,DifferentiableAt ℝ ((B q).θ∘(B k).θ.symm:Ω→Ω) ((B k).θ q))
    (pos:∀q∈E₀,∀u:Ω,u≠0 → 0<c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ q) u u)
    (angleInv:∀u∈(B k).θ.target,(θ j.1 j.2).symm u=mark.symm ((B k).θ.symm u)):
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
      ∀(old:Bool×Q)(terminal:Σ i,J i)(u:Bool×Q)(x:ActualFillingDouble d)(q:Z),
      let source:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let b:=(L.symm y).1
      let β:=(B k).θ q
      let i:=R.label j
      let angle(t:ℝ×Ω):Ω:=(B k).θ (mark (P.eval t.1 (mark.symm ((B k).θ.symm t.2))))
      q∈E₀ → x∈source.room (.switch j u) → (L.symm y).2=β →
      g*(ε/4)≤|b| → |b|≤g*(3*ε/4) → 
      F.kind i=.nondegenerate → F.κ i=κ → F.timeUnits i=1 → F.gapUnits i=g → F.scale i=ε →
      F.Γ j (1,(L.symm y).2)=1 →
      F.γ j (1,(L.symm y).2)=c30rTod5GenuineMixedLimitingAngularGram (B k).g β →
      ∀DP:(ℝ×Ω)→L[ℝ]Ω,HasFDerivAt angle DP (0,β) →
      DP (1,0)=F.producesIntrinsicCaps.drift j (1,y) →
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-F.producesIntrinsicCaps.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) v v<0:=by
  obtain ⟨w,wp,pay⟩:=
    c30rTod5_the_same_mixed_angle_room_and_its_actual_raw_writer_pay_uniform_timelikeness_of_the_installed_switch
      (I:=I) (J:=Σ i,J i) (τ:=τ) G κ kp B k E₀ EC Em dθ pos
  let width:=min (min w η) (min (B k).ζ (Real.exp (-l)))
  refine ⟨width,lt_min (lt_min wp ηp) (lt_min (B k).positive (Real.exp_pos _)),?_⟩
  intro c p φ D L A R S₀ W F K d C ε native dom read install g gp εwidth shape old terminal u x q source y b β i angle qb xs βread lo hi kind kp' time gap scale Γread γread DP ps shift v
  have wd:ε<w:=εwidth.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd:ε<η:=εwidth.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have sd:ε<(B k).ζ:=εwidth.trans_le ((min_le_right _ _).trans (min_le_left _ _))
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
  let a:=c30rTod5CanonicalTravelSlots.symm (r,r,β)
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
  have bθ:q∈(B k).θ.source:=(B k).use (Em qb)
  have idθ:mark (mark.symm q)=q:=mark.apply_symm_apply q
  have pθ:∀ᶠ a in 𝓝 β,angle (0,a)=a:=by
    filter_upwards [(B k).θ.open_target.mem_nhds ((B k).θ.map_source bθ)] with a ha
    change (B k).θ (mark (P.eval 0 (mark.symm ((B k).θ.symm a))))=a
    rw [P.zero,mark.apply_symm_apply,(B k).θ.right_inv ha]
  have ao:a∈(B k).O:=by
    have aa:a=c30rTod5GenuineMixedAngularInjection β+r • (eAxis 0+eAxis 1):=by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [a,c30rTod5CanonicalTravelSlots,c30rTod5GenuineMixedAngularInjection,eAxis] <;> rfl
    rw [aa]
    exact (B k).inside _ ((B k).foot q (Em qb)) r ⟨rp.le,ru.trans sd.le⟩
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
  have tθ:∀ᶠ z':E in 𝓝 z,(S' z').2.2∈(B k).θ.target:=by
    have t:(S' z).2.2=β:=by
      change (L.symm (actualAxisRepack z).2).2=_
      rw [absz]
      exact βread
    exact ((continuous_snd.comp (continuous_snd.comp S'.continuous)).continuousAt :
      ContinuousAt (fun w:E=>(S' w).2.2) z)
      ((B k).θ.open_target.mem_nhds (show (S' z).2.2∈(B k).θ.target by rw [t];exact (B k).θ.map_source bθ))
  have qr:∀ᶠ z':E in 𝓝 z,
      q₀ (actualAxisRepack z').2=(e j.1).symm (-Real.log (rad (S' z').2.1),mark.symm ((B k).θ.symm (S' z').2.2)):=by
    filter_upwards [hT,tθ] with z' h hθ
    have J:=c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
      e c p θ D L A dom read j g gp shape (actualAxisRepack z').2 h
    have e0:=J.2.2.2.2.2.1
    change q₀ (actualAxisRepack z').2=(e j.1).symm
      (-Real.log (rad (S' z').2.1),mark.symm ((B k).θ.symm (S' z').2.2))
    rw [←angleInv _ hθ]
    exact e0.symm
  have projG:=c30rTod5_a_true_signed_quotient_inverse_and_one_actual_positive_normal_center_pay_the_whole_original_rindler_spacetime_germ
    N (e j.1) l mark G κ η P PC flight event k (B k) L rad q₀ b (mark.symm q)
    r rfl rd.continuousAt ⟨rp,ru.trans_lt hd⟩ lR (idθ.symm ▸ bθ)
  have eq:V=ᶠ[𝓝 z] ((B k).X∘c30rTod5LiteralSignedMixedRindlerTransition L κ rad angle):=by
    simp only [idθ] at projG
    exact projG ao qr
  exact pay N Qe W F install old terminal j u x q b dr sgn rad angle DP V xs qb
    (rr.symm ▸ (show r∈Ioo (0:ℝ) w from ⟨rp,ru.trans_lt wd⟩)) yr kind kp' time Γread γread s₂ dr' rr.symm rd ps pθ shift eq raw

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_physical_annulus_supplies_the_own_installed_timelike_phase_on_every_late_signed_copy
