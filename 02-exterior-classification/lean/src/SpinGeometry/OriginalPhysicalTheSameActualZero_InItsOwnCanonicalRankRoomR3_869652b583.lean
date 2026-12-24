import C30RSeatHorizontalCanonicalFrame
import C30RSeatHorizontalPhysicalExhaustion
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_ERNST_AND_THE_ORIGINAL_KILLING_SECTION_DEFINE_ONE_GLOBAL_TRANSFORMED_METRIC_WHOSE_NATIVE_TENSOR_PULL_IS_THE_CERTIFIED_FORWARD_TRANSFORM_M83
import TOD2_FORWARD_KN_ACTUAL_EVERY_NATIVE_SECTION_CHART_OF_THE_ORIGINAL_SMOOTH_GRAPH_HAS_A_REAL_SMOOTH_CLOCK_AND_ITS_TRUE_FOUR_DIFFERENTIALS_AT_EVERY_POINT_NOT_ONLY_THE_CHART_CENTER_M81

/-! The actual zero-parameter metric used by M177, pulled back into the
unadapted original product room, is the canonical ranked metric used
by the genuine maximal graph equation. The spatial clock rows are
minus the derivatives of this same height, not zero in this room. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Tod3.RestHarmonic Tod3.StationaryRicci
  Tod3.StationaryTransform Tod3.ChartCovariance Tod3.Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_the_true_M177_metric_in_the_original_unnormalized_height_room_is_the_canonical_rank_metric_of_the_same_actual_zero_graph
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (a1 : D.a=1) (ea : D.electric=Q.a) (eb : D.magnetic=Q.b) (eψ : D.twist=Q.ψ)
    (u : C30RBase H→ℝ) (p : C30RBase H) (z : SpaceTimeModel)
    (hz : c30rInsideSource H p z) (hf : c30rOriginalF H (c30rSourceRoom D p z)<1) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ : C30RBase H→H.actualOutsideOpen := fun x=>D.product (u x,x)
    let r := c30rSourceRoom D p
    let J : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel r z
    let w := c30rNativeHeight H u p
    let v := c30rCanonicalHeightGauge D Q p 0 w
    let A := c30rSourceRankField D Q p 0 v
    ContMDiff CutModel RModel ∞ u →
    ∀ i j : Ix4,
      knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ (r z) (J (eAxis i)) (J (eAxis j))=A z i j := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ r J w v A uc
  let x := r z
  let B : ChartBilinear := H.g x
  let T : SpaceTimeModel := H.T x
  let c := actualRecoveryOriginalSectionClock H D σ
  let dt : SpaceTimeModel→L[ℝ]ℝ := mfderiv STModel RModel c x
  let g := c30rSourceMetric D p z
  let d := c30rOriginalActiveD D Q p 0 z
  let L := c30rSourceL D Q p 0 z
  let a : SpaceTimeModel→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let b : SpaceTimeModel→L[ℝ]SpaceModel := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let y := b z
  have rS := c30rSourceRoomSmooth D p z hz
  have ss : ContMDiff CutModel STModel ∞ σ := D.productSmooth.comp (uc.prodMk contMDiff_id)
  let event : H.actualOutsideOpen := D.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm y)
  have rE : event.val=x := rfl
  have sameClock : c∘r=(fun s=>a s-w (b s)) := by
    funext s
    let q := (extChartAt CutModel p).symm (actualAxisRepack s).2
    let ev : H.actualOutsideOpen := D.product ((actualAxisRepack s).1,q)
    have et : (c30rSourceRoom D p s)=ev.val := rfl
    have oq : H.actualOrbitProjection ev=q := D.orbit (actualAxisRepack s).1 q
    change c (c30rSourceRoom D p s)=_
    rw [et]
    have clk : c ev.val=D.a*((D.product.symm ev).1-(D.product.symm (σ (H.actualOrbitProjection ev))).1) :=
      actual_recovery_extended_DOC_read_on_its_physical_source H 0 _ ev
    rw [clk,oq]
    change D.a*((D.product.symm (D.product ((actualAxisRepack s).1,q))).1-
      (D.product.symm (D.product (u q,q))).1)=_
    rw [D.product.symm_apply_apply,D.product.symm_apply_apply,a1,one_mul]
    rfl
  have yT : y∈(extChartAt CutModel p).target := hz
  have ei : ContMDiffAt CutModel CutModel ∞ (extChartAt CutModel p).symm y :=
    (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds yT)
  have wS : ContMDiffAt CutModel RModel ∞ w y := uc.contMDiffAt.comp y ei
  have wD : DifferentiableAt ℝ w y := (contMDiffAt_iff_contDiffAt.mp wS).differentiableAt (by simp)
  have cS : MDifferentiableAt STModel RModel c x := by
    rw [←rE]
    exact (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss event).mdifferentiableAt (by simp)
  have qD : HasFDerivAt (fun s=>a s-w (b s)) (a-(fderiv ℝ w y).comp b) z := by
    have hw : HasFDerivAt w (fderiv ℝ w (b z)) (b z) := wD.hasFDerivAt
    have wb : HasFDerivAt (w∘b) ((fderiv ℝ w y).comp b) z := hw.comp z b.hasFDerivAt
    exact a.hasFDerivAt.sub wb
  have cc : mfderiv STModel RModel (c∘r) z=a-(fderiv ℝ w y).comp b := by
    rw [sameClock,mfderiv_eq_fderiv,qD.fderiv]
  have dd : dt.comp J=a-(fderiv ℝ w y).comp b :=
    (mfderiv_comp z cS (rS.mdifferentiableAt (by simp))).symm.trans cc
  have jt : J (eAxis 0)=T := c30rSourceClockIsOriginal D p z hz
  have t0 : dt (J (eAxis 0))=1 := by
    have E := congrArg (fun C : SpaceTimeModel→L[ℝ]ℝ=>C (eAxis 0)) dd
    change dt (J (eAxis 0))=(actualAxisRepack (eAxis 0)).1 -
      fderiv ℝ w y (actualAxisRepack (eAxis 0)).2 at E
    rw [actual_axisRepack_axis0] at E
    simpa only [map_zero,sub_zero] using E
  have ti (i : Ix3) : dt (J (eAxis i.succ))= -(c30rHeightSlope w z i) := by
    have e : actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i) := by
      apply Prod.ext
      · change (if (0:Ix4)=i.succ then (1:ℝ) else 0)=0
        simp [Ne.symm (Fin.succ_ne_zero i)]
      · ext k
        simp [actualAxisRepack,actualAxisRepackLinear,eAxis,endUnitAxis,eq_comm]
    calc
      _=(a-(fderiv ℝ w y).comp b) (eAxis i.succ) :=
        congrArg (fun C : SpaceTimeModel→L[ℝ]ℝ=>C (eAxis i.succ)) dd
      _=_ := by
        change (actualAxisRepack (eAxis i.succ)).1 -
          fderiv ℝ w y (actualAxisRepack (eAxis i.succ)).2 = -(fderiv ℝ w y (endUnitAxis i))
        rw [e,zero_sub]
  have lam : c30rSourceLambda 0=1 := by norm_num [c30rSourceLambda]
  have qp : 0<1+B T T := by
    change -(B T T)<1 at hf
    linarith only [hf]
  have ld : L=d/(1+B T T) := by
    change d/(1-c30rSourceLambda 0*(-B T T))=d/(1+B T T)
    rw [lam,one_mul,sub_neg_eq_add]
  have lq : L*(1+B T T)=d := by rw [ld,div_mul_cancel₀ _ qp.ne']
  have ern : knActualRawPhysicalMarkedErnst H D x=actualPhysicalErnst H Q.a Q.b Q.ψ x := by
    apply Complex.ext <;> simp [knActualRawPhysicalMarkedErnst,actualPhysicalErnst,a1,ea,eb,eψ,pow_two,Complex.mul_re,Complex.mul_im]
  have de : Complex.normSq ((1-knActualRawPhysicalMarkedErnst H D x)/2)=d := by
    rw [ern]
    change Complex.normSq ((1-actualPhysicalErnst H Q.a Q.b Q.ψ (r z))/2)=
      Complex.normSq (denominator ((1-actualPhysicalErnst H Q.a Q.b Q.ψ (r z))/2) ((0:ℝ):ℂ))
    simp [denominator]
  have chi0 : chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2)=
      (1-knActualRawPhysicalMarkedErnst H D x)/2 := by
    simp [chiAngle,cosAngle,denominator,Real.cos_pi_div_two]
  let P := knActualOriginalSectionPrimitiveCLM B T dt d
  have old (i j : Ix4) : g i j=B (J (eAxis i)) (J (eAxis j)) := rfl
  have pv (i : Ix4) : P (J (eAxis i))=v z i := by
    refine Fin.cases ?_ (fun k=>?_) i
    · change (-(d/(1+B T T)))*B T (J (eAxis 0))+(1-d/(1+B T T))*dt (J (eAxis 0))=1-d
      rw [t0,jt,←ld]
      calc
        _=1-L*(1+B T T) := by ring
        _=_ := by rw [lq]
    · change (-(d/(1+B T T)))*B T (J (eAxis k.succ))+(1-d/(1+B T T))*dt (J (eAxis k.succ))=
        -c30rSourceLambda 0*L*g 0 k.succ-(1-L)*c30rHeightSlope w z k
      rw [ti,←ld,lam,old,jt]
      ring
  let R := knActualOriginalSectionRankCLM T P d
  have col (k : Ix4) : R (J (eAxis k))=J (eAxis k)+(v z k/d) • J (eAxis 0) := by
    change J (eAxis k)+(d⁻¹*P (J (eAxis k))) • T=_
    rw [pv,jt,div_eq_mul_inv,mul_comm]
  intro i j
  change knActualOriginalSectionTransformedMetricCLM B (D.a⁻¹ • H.T x) dt
    (Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2)))
    (J (eAxis i)) (J (eAxis j))=actualRankMetric g stationTime (v z) d i j
  rw [a1,inv_one,one_smul,chi0,de,
    kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows]
  change d*B (R (J (eAxis i))) (R (J (eAxis j)))=_
  rw [col,col]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change d*(g i j+(v z i/d)*g 0 j+(v z j/d)*(g i 0+(v z i/d)*g 0 0))=_
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_M177_metric_in_the_original_unnormalized_height_room_is_the_canonical_rank_metric_of_the_same_actual_zero_graph
