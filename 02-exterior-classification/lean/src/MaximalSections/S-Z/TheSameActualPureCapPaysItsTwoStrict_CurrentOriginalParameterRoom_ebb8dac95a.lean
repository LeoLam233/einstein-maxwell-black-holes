import C30RTod5TheSameInstalledPureCapFourTensorIsItsCurrentLiteralRotatingOrExtremeCurvatureMatrix
import C30RTod5TheActualPureInnerSignedRoomHasOneLinearPhysicalRadiusRechartThatKeepsItsClockAndBothOriginalAnglesR2
import C30RTod5TheGenuineSignedRoundedCapBarrierClockHasItsExactRadialCovectorAndNoArtificialAngleLegsR2
import C30RTod5TheActualBarrierCurvatureTransportUsesOnlyTheTwoOriginalOpenPhysicalChartsWithoutAnyExtensionAssumptionR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
local notation "Ang"=>ℝ×ℝ

variable {M S T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ang}
 {L:(ℝ×Ang)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}

set_option maxHeartbeats 0 in
/-- The strict pure-model pressure and opposite complete mean
curvatures are measured in the actual installed terminal room.
The same chosen even height, physical cutoff radius, actual
angular fields and original four-dimensional metric are used
through the artificial join. -/
theorem c30rTod5_the_very_same_installed_pure_inner_cap_has_its_current_two_power_curvatures_and_strict_pressures_for_each_genuine_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {band:Set ℝ} (P:C30RTod5OriginalAngularCapSeed R band)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
    (s:ℝ)(hs:s∈band)
    (old:Bool×C30RBase H)(terminal:T)(j:T)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (inner:P.kind (R.label j)≠.asymptoticallyFlat)(clock:P.timeUnits (R.label j)=1)
    (r₀:ℝ)(h q:ℝ→ℝ)(hC:ContDiffOn ℝ ∞ h (Ioo (-r₀) r₀))
    (U O:Set SpaceTimeModel)(Uo:IsOpen U)(Oo:IsOpen O)(z:SpaceTimeModel)(zU:z∈U):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let l:=P.gapUnits (R.label j)
    let F:=c30rTod5OldPureCapExactRadiusRechart L l (P.gapUnitsPos (R.label j)).ne'
    let G:Cov2:=fun w=>(W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) (actualAxisRepack w).2
    let S:=fun r=>c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) r
    let Γ:=fun θ:Ang=>P.Γ j (s,θ)
    let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ang=>P.γ j (s,θ))
    let Y:=fun θ:Ang=>P.Y j (s,θ)
    let V:=fun θ:Ang=>P.W j (s,θ)
    (∀ w∈U,F w∈O ∧ w 1∈Ioo (-r₀) r₀ ∧ ∃ x:ActualFillingDouble d,
      x∈R.physicalRoom (.cap j) ∧ x∈(C.chart (.inr j)).source ∧
        C.chart (.inr j) x=(actualAxisRepack (F w)).2)→
    (∀ i k,ContDiffOn ℝ ∞ (fun w=>G w i k) O)→
    (∀ w∈O,(G w).transpose=G w ∧ (G w).det<0)→
    (∀ r∈Ioo (-r₀) r₀,0<S r ∧
      (if P.kind (R.label j)=.nondegenerate then
        0<1-(P.κ (R.label j)*S r)^2*(deriv h r)^2 ∧
        (P.κ (R.label j)*S r)^2*deriv h r/
          Real.sqrt (1-(P.κ (R.label j)*S r)^2*(deriv h r)^2)=q r
      else 0<1-(S r)^4*(deriv h r)^2 ∧
        (S r)^3*deriv h r/Real.sqrt (1-(S r)^4*(deriv h r)^2)=q r) ∧ deriv q r<0)→
    (∀ w∈U,let θ:=c30rTod5DegenerateNativeAngle w
      0<Γ θ ∧ 0<(γ θ).det ∧ DifferentiableAt ℝ Γ θ ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) θ ∧
      DifferentiableAt ℝ V θ ∧ DifferentiableAt ℝ Y θ ∧
      fderiv ℝ Γ θ (V θ)=0 ∧ fderiv ℝ Γ θ (Y θ)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • V y) θ=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y y) θ=0)→
    let f (σ:ℝ) (y:SpaceModel):ℝ:=σ*h ((L.symm y).1/l)
    let p (σ:ℝ):GraphSlopeField:=c30rHeightSlope (f σ)
    0<stationaryGraphPressure G (p 1) (F z) ∧
    0<stationaryGraphPressure G (p (-1)) (F z) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p 1)) (F z)<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p (-1))) (F z):=by
  classical
  intro C l F G S Γ γ Y V geo GC GR radial αγ f p
  let M:=nullFluxBoxMetric G 0 F
  have fcol(w:SpaceTimeModel):actualAxisRepack (F w)=(w 0,L (l*w 1,(w 2,w 3))):=
    (c30rTod5_the_old_pure_cap_exact_radius_rechart_has_the_identical_four_physical_columns
       L l (P.gapUnitsPos (R.label j)).ne' w w).1
  have Mread(w:SpaceTimeModel)(wu:w∈U):
      M w=c30rTod5CurrentInstalledPureInnerCurvatureMatrix P s j w:=by
    obtain ⟨_,_,x,pure,src,read⟩:=geo w wu
    ext i k
    have E:=c30rTod5_the_same_installed_inner_cap_four_tensor_pulls_back_to_its_current_literal_power_curvature_model_at_each_selected_parameter
      N Q P W s hs old terminal j same inner clock F fcol w x pure ⟨src,read⟩ (eAxis k) (eAxis i)
    have pair (g:Cov2) (y u v:SpaceTimeModel):
        actualFillingPair4 (g y) v u=chartB g y u v:=by
      rw [actualFillingPair4,chartB_eval]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [←chartB_axes M w i k,nullFluxBoxMetric_bilinear,zero_add,←pair]
    have K:=chartB_axes (fun _=>c30rTod5CurrentInstalledPureInnerCurvatureMatrix P s j w) w i k
    rw [←K,←pair]
    exact E
  have sumSmooth : ∀ (s:Finset Ix4)(f:Ix4→SpaceTimeModel→ℝ),
      (∀i∈s,ContDiffOn ℝ ∞ (f i) U)→ContDiffOn ℝ ∞ (fun w=>∑i∈s,f i w) U:=by
    intro s
    induction s using Finset.induction_on with
    | empty=>intro f _;simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
    | @insert i s H IH=>
      intro f hh
      simp only [Finset.sum_insert H]
      exact (hh i (Finset.mem_insert_self _ _)).add (IH f (fun j hj=>hh j (Finset.mem_insert_of_mem hj)))
  have MC(i k:Ix4):ContDiffOn ℝ ∞ (fun w=>M w i k) U:=by
    simp only [M,nullFluxBoxMetric_pair,zero_add,chartB_eval]
    apply sumSmooth Finset.univ
    intro i _
    apply sumSmooth Finset.univ
    intro k _
    exact ((GC i k).comp F.contDiff.contDiffOn (fun w W=>(geo w W).1)).mul contDiffOn_const
  have MN(w:SpaceTimeModel)(wu:w∈U):(M w).det<0:=
    nullArea_affineMetric_det_negative G 0 w F (by rw [zero_add];exact (GR (F w) (geo w wu).1).2)
  have MS(w:SpaceTimeModel)(wu:w∈U):(M w).transpose=M w:=by
    let J:=fluxTransferMatrix F.toContinuousLinearMap
    change (J.transpose*G (0+F w)*J).transpose=J.transpose*G (0+F w)*J
    simp only [zero_add]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      (GR (F w) (geo w wu).1).1,←Matrix.mul_assoc]
  have MJ(w:SpaceTimeModel)(wu:w∈U):
      MetricJetAt M w ∧ MetricJetAt (fun x=>(M x)⁻¹) w ∧ (M w).transpose=M w:=by
    refine ⟨fun i k=>((MC i k w wu).contDiffAt (Uo.mem_nhds wu)).differentiableAt (by norm_num),?_,MS w wu⟩
    intro i k
    exact (((actualMatrix_inverse_coefficient_contDiffOn U M MC (fun w W=>(MN w W).ne)) i k w wu).contDiffAt
      (Uo.mem_nhds wu)).differentiableAt (by norm_num)
  have xp(r:ℝ)(rp:r∈Ioo (-r₀) r₀):0<S r:=(radial r rp).1
  have out:let b:=c30rTod5TrueRoundedCapHeightSlope h
      0<stationaryGraphPressure M (b 1) z ∧ 0<stationaryGraphPressure M (b (-1)) z ∧
      chartVectorDivergence M (stationaryGraphNormalCoord M (b 1)) z<0 ∧
      0<chartVectorDivergence M (stationaryGraphNormalCoord M (b (-1))) z:=by
    cases k:P.kind (R.label j) with
    | asymptoticallyFlat=>exact (inner k).elim
    | nondegenerate=>
      have pos(r:ℝ)(Rr:r∈Ioo (-r₀) r₀):0<P.κ (R.label j)*S r:=
        mul_pos (P.κPos _ k) (xp r Rr)
      exact c30rTod5_the_same_chosen_physical_rounded_nondegenerate_power_height_has_both_opposite_strict_curvature_signs_in_every_genuine_cap_room
        r₀ (fun r=>P.κ (R.label j)*S r) q h pos hC
        (fun r pr=>by 
          have t:=(radial r pr).2
          rw [if_pos k] at t
          exact ⟨t.1.1,t.1.2,t.2⟩)
        M U Uo (fun w W=>(geo w W).2.1) Γ γ Y 
        (fun w W=>by rw [Mread w W];simp only [c30rTod5CurrentInstalledPureInnerCurvatureMatrix,k];rfl)
        MJ 
        (fun w W=>by obtain ⟨a,b,c,d,_,e,_,f,_,g⟩:=αγ w W;exact ⟨a,b,c,d,e,f,g⟩) z zU
    | degenerate=>
      have nd:P.kind (R.label j)≠.nondegenerate:=fun h=>by rw [k] at h;cases h
      exact c30rTod5_the_same_chosen_physical_rounded_degenerate_power_height_has_both_opposite_strict_curvature_signs_in_every_genuine_cap_room
        r₀ S q h xp hC
        (fun r pr=>by
          have t:=(radial r pr).2
          rw [if_neg nd] at t
          exact ⟨t.1.1,t.1.2,t.2⟩)
        M U Uo (fun w W=>(geo w W).2.1) Γ γ V Y
        (fun w W=>by rw [Mread w W];simp only [c30rTod5CurrentInstalledPureInnerCurvatureMatrix,k];rfl)
        MJ αγ z zU
  let ρ:SpaceModel→L[ℝ]ℝ:=(l⁻¹:ℝ) • ((ContinuousLinearMap.fst ℝ ℝ Ang).comp L.symm.toContinuousLinearMap)
  have ρv(w:SpaceModel):ρ w=(L.symm w).1/l:=by
    change l⁻¹*(L.symm w).1=(L.symm w).1/l
    rw [div_eq_mul_inv,mul_comm]
  have ζ(w:SpaceTimeModel):ρ (actualAxisRepack (F w)).2=w 1:=by
    rw [ρv,fcol w]
    change (L.symm (L (l*w 1,(w 2,w 3)))).1/l=_
    rw [L.symm_apply_apply]
    exact mul_div_cancel_left₀ _ (P.gapUnitsPos (R.label j)).ne'
  have each (a:ℝ) (pp:0<stationaryGraphPressure M (c30rTod5TrueRoundedCapHeightSlope h a) z):
      0<stationaryGraphPressure G (p a) (F z) ∧
      chartVectorDivergence M (stationaryGraphNormalCoord M (c30rTod5TrueRoundedCapHeightSlope h a)) z=
        chartVectorDivergence G (stationaryGraphNormalCoord G (p a)) (F z):=by
    let φ:=c30rTod5TrueComparisonClock (f a) 0
    let ψ:SpaceTimeModel→ℝ:=fun w=>w 0-a*h (w 1)
    let b:=c30rTod5TrueRoundedCapHeightSlope h a
    let ps:SpaceTimeModel→L[ℝ]SpaceModel:=
      (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
    have fe (y:SpaceModel):f a y=a*h (ρ y):=by dsimp only [f];rw [ρv]
    have hSmooth(w:SpaceTimeModel)(wu:w∈U):ContDiffAt ℝ ∞ h (w 1):=
      (hC (w 1) (geo w wu).2.1).contDiffAt (isOpen_Ioo.mem_nhds (geo w wu).2.1)
    have af (w:SpaceTimeModel)(wu:w∈U):ContDiffAt ℝ ∞ (f a) (ps (F w)):=by
      have eq:f a=fun y=>a*h (ρ y):=funext fe
      rw [eq]
      change ContDiffAt ℝ ∞ (fun y=>a*h (ρ y)) ((actualAxisRepack (F w)).2)
      have d:ContDiffAt ℝ ∞ h (ρ (actualAxisRepack (F w)).2):=by rw [ζ];exact hSmooth w wu
      exact contDiffAt_const.mul (d.comp _ ρ.contDiff.contDiffAt)
    have eq:ψ=ᶠ[𝓝 z](fun w=>(1:ℝ)*φ (F w)+0):=Eventually.of_forall (fun w=>by
      have T:(F w) 0=w 0:=by
        change (actualAxisRepack (F w)).1=_
        rw [fcol w]
      unfold ψ φ c30rTod5TrueComparisonClock
      change w 0-a*h (w 1)=1*((F w) 0-f a ((actualAxisRepack (F w)).2)+0)+0
      rw [T,fe,ζ,add_zero,one_mul,add_zero])
    have pd(i:Ix3):DifferentiableAt ℝ (fun w=>p a w i) (F z):=by
      have HF:ContDiffAt ℝ 1 (fderiv ℝ (f a)) (ps (F z)):=
        (af z zU).fderiv_right (by simp [minSmoothness])
      let e : (SpaceModel→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)
      change DifferentiableAt ℝ (e∘fderiv ℝ (f a)∘ps) (F z)
      exact (e.differentiableAt.comp _ (HF.differentiableAt (by norm_num))).comp _ ps.differentiableAt
    have qd:=c30rTod5_the_same_original_even_cap_height_gives_native_differentiable_slope_in_every_true_four_room
      h a z ((hSmooth z zU).of_le (by simp))
    have ppU:∀ᶠ w in 𝓝 z,0<stationaryGraphPressure M b w:=by
      have CI (i j:Ix4):ContDiffOn ℝ ∞ (fun w=>(M w)⁻¹ i j) U:=
        actualMatrix_inverse_coefficient_contDiffOn U M MC (fun w W=>(MN w W).ne) i j
      have cb (i:Ix3):ContinuousAt (fun w=>b w i) z:=(qd i).continuousAt
      have CInv(i j:Ix4):ContinuousAt (fun w=>(M w)⁻¹ i j) z:=
        (CI i j).continuousOn.continuousAt (Uo.mem_nhds zU)
      have sumCont : ∀ (s:Finset Ix3)(v:Ix3→SpaceTimeModel→ℝ),
          (∀i∈s,ContinuousAt (v i) z) → ContinuousAt (fun w=>∑i∈s,v i w) z:=by
        intro s
        induction s using Finset.induction_on with
        | empty=>intro v _;simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : SpaceTimeModel=> (0:ℝ)) z)
        | @insert i s H IH=>
          intro v hv
          simp only [Finset.sum_insert H]
          exact (hv i (Finset.mem_insert_self _ _)).add (IH v (fun j hj=>hv j (Finset.mem_insert_of_mem hj)))
      have sum₁:ContinuousAt (fun w=>∑ i:Ix3,(M w)⁻¹ 0 i.succ*b w i) z:=
        sumCont Finset.univ _ (fun i _=>(CInv 0 i.succ).mul (cb i))
      have sum₂:ContinuousAt (fun w=>∑ i:Ix3,∑ j:Ix3,(M w)⁻¹ i.succ j.succ*b w i*b w j) z:=
        sumCont Finset.univ _ (fun i _=>sumCont Finset.univ _ (fun j _=>
          ((CInv i.succ j.succ).mul (cb i)).mul (cb j)))
      have pC:ContinuousAt (stationaryGraphPressure M b) z:=
        (((continuousAt_const.sub (CInv 0 0)).add (continuousAt_const.mul sum₁)).sub sum₂)
      exact pC.eventually (Ioi_mem_nhds pp)
    have Pp:∀ᶠ w in 𝓝 z,
      w∈U ∧ F w∈O ∧
      (∃D:SpaceTimeModel≃L[ℝ]SpaceTimeModel,D.toContinuousLinearMap=fderiv ℝ F w) ∧
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ φ (F w) ∧ DifferentiableAt ℝ ψ w ∧
      (∀u v,chartB G (F w) (fderiv ℝ F w u) (fderiv ℝ F w v)=(1:ℝ)^2*chartB M w u v) ∧
      graphActualClockCovector φ (F w)=actualFillingTimeGraphConormal (p a (F w)) ∧
      graphActualClockCovector ψ w=actualFillingTimeGraphConormal (b w) ∧
      0<stationaryGraphPressure M b w:=by
      filter_upwards [Uo.eventually_mem zU,ppU] with w wu pr
      have D:fderiv ℝ F w=F.toContinuousLinearMap:=F.toContinuousLinearMap.hasFDerivAt.fderiv
      have dif: DifferentiableAt ℝ (f a) (ps (F w)):=(af w wu).differentiableAt (by simp)
      have pw:DifferentiableAt ℝ φ (F w):=
        ((axisRead 0).differentiableAt.sub (dif.comp _ ps.differentiableAt)).add (differentiableAt_const _)
      have qc:=c30rTod5_the_original_signed_cap_defining_clock_has_exactly_its_true_single_radial_height_covector
        h a w ((hSmooth w wu).differentiableAt (by simp))
      refine ⟨wu,(geo w wu).1,⟨F,D.symm⟩,F.differentiableAt,pw,qc.1,?_,?_,qc.2,pr⟩
      · intro u v
        rw [D]
        change chartB G (F w) (F u) (F v)=(1:ℝ)^2*chartB M w u v
        simpa only [M,zero_add,one_pow,one_mul] using (nullFluxBoxMetric_bilinear G 0 F w u v).symm
      · exact c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height (f a) 0 (F w) dif
    have done:=c30rTod5_the_actual_barrier_pressure_and_curvature_transport_need_only_the_two_open_physical_metric_rooms
      G M F z (p a) b φ ψ 1 1 0 zero_lt_one zero_lt_one O U Oo Uo zU (geo z zU).1 GC MC
      (fun w W=>(GR w W).1) MS (fun w W=>(GR w W).2) MN pd qd F.contDiff.contDiffAt eq Pp
    simpa only [one_mul] using done
  obtain ⟨pHi,KHi⟩:=each 1 out.1
  obtain ⟨pLo,KLo⟩:=each (-1) out.2.1
  exact ⟨pHi,pLo,KHi ▸ out.2.2.1,KLo ▸ out.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_very_same_installed_pure_inner_cap_has_its_current_two_power_curvatures_and_strict_pressures_for_each_genuine_parameter
