import TOD2_C30R_ACTUAL_IN_THE_TRUE_DOUBLE_ZERO_BRANCH_THE_ORIGINAL_KOMAR_TWO_FORM_IS_EXACTLY_THE_SAME_PHASED_REAL_MAXWELL_TIMES_MINUS_TWICE_THE_OLD_KILLING_LAPSE_M468
import TOD2_C30R_ACTUAL_AT_A_GENUINE_FIXED_EVENT_THE_ORIGINAL_ZERO_KOMAR_FORM_ALONE_FORCES_THE_SAME_STATIONARY_GENERATOR_TO_VANISH_ON_A_TRUE_OPEN_ROOM_M467
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_BIFURCATING_LABEL_PRODUCES_ALL_MARKED_HODGE_PHASED_AND_KILLING_RETIMED_FARADAY_AND_CORRECTED_KOMAR_FORMS_WITH_ZERO_MIXED_DATA_ON_BOTH_TRUE_NULL_AXES_M111
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

/-! Static rigidity at a true original double horizon label, not at a
coordinate image of the final maximal graph. The same original
tangential stationary vector lies in the spacelike physical lip;
continuity from its actual DOC side makes it zero. The true uncorrected
Komar form is a vanishing scalar times the same smoothly readable
phased electromagnetic field, so its trace is also zero. Actual
exponential equivariance then contradicts timelikeness on a whole
nonempty original side. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_the_same_old_Komar_Maxwell_lapse_identity_excludes_each_true_registered_original_double_horizon_label_without_any_final_graph_trace
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (θ:ℝ)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (plus:l.point∈H.HplusClosed) (minus:l.point∈H.HminusClosed):
    let α:=D.a⁻¹
    let f:=fun x:M=> -(H.g x (α • H.T x) (α • H.T x))
    let K:=actualOriginalKillingTensor H
    let B:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    (∀x∈H.outside,0<f x ∧ ∀u v:TVec x,α*K x u v= -2*Real.sqrt (f x)*B x u v) → False := by
  classical
  intro α f K B static
  let p:=l.point
  let e:=extChartAt STModel p
  let z:=e p
  let g:=coordTensor H.g p
  let V:=writtenGenerator H.flow p
  let L:=writtenKillingTwo g V
  have pS:p∈e.source:=mem_extChartAt_source p
  have zT:z∈e.target:=e.map_source pS
  have back:e.symm z=p:=e.left_inv pS
  have aP:0<α:=inv_pos.mpr D.a0
  obtain ⟨C,side,W,F,_B,_KR,_KI,os,pc,sub,germ,oW,zW,Wt,smooth,agree,tangent,spacelike,_⟩:=
    H.kn_actual_the_original_bifurcating_label_carries_the_actual_ADM_retimed_corrected_Komar_pair_and_the_genuine_Hodge_duality_phased_Faraday_pair_in_one_smooth_side_room_with_both_true_null_angular_traces_zero D l plus minus θ
  let Y:=OriginalCornerTransversePlane C.axis
  let J:=fun v:Y=>z+C.frame (C.timeActualLip v,C.spatialActualLip v)
  change V z∈(fderiv ℝ J 0).range at tangent
  change ∀v:Y,v≠0→0<chartB g z (fderiv ℝ J 0 v) (fderiv ℝ J 0 v) at spacelike
  have Treg:V z=chartForward p p (H.T p):=by
    have h:=writtenGenerator_eq_actual H p z zT
    change V z=chartForward p (e.symm z) (H.T (e.symm z)) at h
    rwa [back] at h
  have sc(x:M):f x= -(α^2*H.g x (H.T x) (H.T x)):=by
    change -(H.g x (α • H.T x) (α • H.T x))=_
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have fc:Continuous f:=by
    rw [funext sc]
    exact (continuous_const.mul H.actual_stationary_square_continuous).neg
  have bound:0≤f p:=by
    have h:side⊆{x:M|0≤f x}:=fun x hx=>(static x (sub hx)).1.le
    exact closure_minimal h (isClosed_le continuous_const fc) pc
  have oldSquare:H.g p (H.T p) (H.T p)≤0:=by
    by_contra! positive
    have hp:=mul_pos (sq_pos_of_pos aP) positive
    rw [sc p] at bound
    linarith only [hp,bound]
  have T0:H.T p=0:=by
    obtain ⟨w,hw⟩:=tangent
    change (fderiv ℝ J 0) w = V z at hw
    have w0:w=0:=by
      by_contra ne
      have h:=spacelike w ne
      change 0 < chartB g z (fderiv ℝ J 0 w) (fderiv ℝ J 0 w) at h
      rw [hw,Treg] at h
      have read := chartB_read_at_source H.g p p pS (chartForward p p (H.T p)) (chartForward p p (H.T p))
      rw [chartBackward_forward p p pS] at read
      exact (not_lt_of_ge oldSquare) (read ▸ h)
    have hz:V z=0:=by rw [←hw,w0,map_zero]
    have r:=congrArg (chartBackward p p) (Treg.symm.trans hz)
    rwa [chartBackward_forward p p pS,map_zero] at r
  have fz:f p=0:=by change -(H.g p (α • H.T p) (α • H.T p))=0;simp [T0]
  letI : NeBot (𝓝[side] p):=mem_closure_iff_nhdsWithin_neBot.mp pc
  have ec:ContinuousAt e p:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds pS)
  have eLim:Tendsto e (𝓝[side] p) (𝓝 z):=ec.tendsto.mono_left nhdsWithin_le_nhds
  have ac:Tendsto (fun x=>Real.sqrt (f x)) (𝓝[side] p) (𝓝 0):=by
    have h:ContinuousAt (fun x=>Real.sqrt (f x)) p:=Real.continuous_sqrt.continuousAt.comp fc.continuousAt
    simpa only [fz,Real.sqrt_zero] using (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=side)))
  have vC:ContDiffAt ℝ 2 V z:=(H.norm_original_true_written_killing p zT).1
  have gC:ContDiffAt ℝ 2 (chartB g) z:=((actualChartB_smooth H.g H.g_smooth p).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds zT)).of_le (by simp)
  have one(i:Ix4):ContDiffAt ℝ 2 (fun x=>writtenKillingOne g V x i) z:=
    (gC.clm_apply vC).clm_apply contDiffAt_const
  have rowCont(i j:Ix4):ContinuousAt (fun x=>chartPartial (fun q=>writtenKillingOne g V q j) x i) z :=
    (((one j).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).continuousAt
  have lC(i j:Ix4):ContinuousAt (fun x=>L x i j) z:=(rowCont i j).sub (rowCont j i)
  have Wnear:∀ᶠ x in 𝓝[side] p,e x∈W:=eLim.eventually (oW.mem_nhds zW)
  have snear:∀ᶠ x in 𝓝[side] p,x∈e.source:=
    ((isOpen_extChartAt_source p).eventually_mem pS).filter_mono nhdsWithin_le_nhds
  have zeroL(i j:Ix4):L z i j=0:=by
    have fc₁:ContinuousAt (fun x=>F x i j) z:=((smooth i j).1.contDiffAt (oW.mem_nhds zW)).continuousAt
    have fLim:Tendsto (fun x=>F (e x) i j) (𝓝[side] p) (𝓝 (F z i j)):=fc₁.tendsto.comp eLim
    have boundK:Tendsto (fun x=>α*L (e x) i j) (𝓝[side] p) (𝓝 (α*L z i j)):=
      tendsto_const_nhds.mul ((lC i j).tendsto.comp eLim)
    have boundF:Tendsto (fun x=> -2*Real.sqrt (f x)*F (e x) i j) (𝓝[side] p) (𝓝 0):=by
      have cLim:Tendsto (fun _ : M =>(-2:ℝ)) (𝓝[side] p) (𝓝 (-2)):=tendsto_const_nhds
      have lim:=(cLim.mul ac).mul fLim
      simpa only [mul_zero,zero_mul] using lim
    have physical:(fun x=>α*L (e x) i j)=ᶠ[𝓝[side] p](fun x=> -2*Real.sqrt (f x)*F (e x) i j):=by
      filter_upwards [self_mem_nhdsWithin,Wnear,snear,agree.filter_mono (nhdsWithin_le_nhds (s:=side))]
        with x xside xW xS a
      have k:=actualKillingTwo_is_exteriorOne H p (e x) (Wt xW) i j
      change coordTensor K p (e x) i j=L (e x) i j at k
      have b := (a xside xW).1
      change F (e x)=coordTensor B p (e x) at b
      rw [←k,b]
      have backx : e.symm (e x)=x:=e.left_inv xS
      have xout : e.symm (e x) ∈ H.outside := backx.symm ▸ sub xside
      have same := (static (e.symm (e x)) xout).2
        (mfderiv STModel STModel e.symm (e x) (eAxis i))
        (mfderiv STModel STModel e.symm (e x) (eAxis j))
      rw [congrArg f backx] at same
      exact same
    have zlim:α*L z i j=0:=tendsto_nhds_unique boundK (boundF.congr' physical.symm)
    exact (mul_eq_zero.mp zlim).resolve_left aP.ne'
  have pureK(i j:Ix4):coordTensor K p z i j=0:=by
    have h:=actualKillingTwo_is_exteriorOne H p z zT i j
    change coordTensor K p z i j=L z i j at h
    exact h.trans (zeroL i j)
  have kP(u v:TVec p):K p u v=0:=by
    have h:=chartB_read_at_source K p p pS (chartForward p p u) (chartForward p p v)
    have zval:chartB (coordTensor K p) z (chartForward p p u) (chartForward p p v)=0:=by
      simp only [chartB_eval,pureK,zero_mul,Finset.sum_const_zero]
    simpa only [chartBackward_forward p p pS] using h.symm.trans zval
  obtain ⟨U,uO,pu,inU⟩:=
    kn_actual_the_original_Killing_zero_one_jet_at_one_event_gives_zero_on_a_genuine_open_normal_room H p T0 kP
  have inSide:∀ᶠ x in 𝓝[side] p,x∈side:=self_mem_nhdsWithin
  have nearU:∀ᶠ x in 𝓝[side] p,x∈U:=(uO.eventually_mem pu).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,qs,qU⟩:=(inSide.and nearU).exists
  have gt:0<f q:=(static q (sub qs)).1
  change 0< -(H.g q (α • H.T q) (α • H.T q)) at gt
  simpa [inU q qU] using gt

theorem kn_actual_the_true_static_double_zero_Dirac_branch_excludes_every_genuine_old_double_horizon_label_without_extending_the_final_clock
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let T:=fun z:M=>D.a⁻¹ • H.T z
    let U:=fun z:M=>(1-knActualRawPhysicalMarkedErnst H D z)/2
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0) →
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q) → Complex.normSq Q=1 →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point∈H.HplusClosed→l.point∈H.HminusClosed→False := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI : MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  letI : BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q T U t R E₀ Z G K N src preg zero rad extreme phase ss ce ci l plus minus
  exact kn_actual_the_same_old_Komar_Maxwell_lapse_identity_excludes_each_true_registered_original_double_horizon_label_without_any_final_graph_trace
    H D θ l plus minus (kn_actual_the_original_static_double_zero_inverse_gives_the_exact_Komar_maxwell_lapse_relation_before_any_end_geometry
      H D mass r rc rp σo σ os sec n un la C orient θ G K src preg zero rad extreme phase ss ce ci)

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_old_Komar_Maxwell_lapse_identity_excludes_each_true_registered_original_double_horizon_label_without_any_final_graph_trace
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_static_double_zero_Dirac_branch_excludes_every_genuine_old_double_horizon_label_without_extending_the_final_clock
