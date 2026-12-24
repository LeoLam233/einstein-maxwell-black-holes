import C30RSeatSpin.OriginalPhysicalTheTrueOpenSharpCoreTileContainsEveryTimeTranslateOfTheSamePhysicalOrbitEvenAtZeroParameter

/-! The conformal comparison scalar on the true quotient is the
one original canonical Ernst/rank scalar, read at stationary
time zero. It is already jointly continuous in the physical
parameter and orbit variable and keeps its value at every
original stationary time. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.SwitchedFlux
open Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rTod2OriginalStationaryComparisonL (D : RestActualOriginalPhysicalEndReceipt H τ)
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (q : C30RBase H) : ℝ :=
  c30rGlobalL Q s (D.product (0,q)).val

theorem c30rTod2_joint_original_source_L_is_smooth_on_the_very_same_physical_parameter_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (w : ℝ×SpaceTimeModel)
    (W : w∈c30rTod5ActualOpenRawSharpRoom D Q p) :
    ContDiffAt ℝ ∞ (fun z : ℝ×SpaceTimeModel=>c30rSourceL D Q p z.1 z.2) w := by
  let e := fun z : ℝ×SpaceTimeModel=>(z.1,c30rOldData D Q p z.2)
  have ec : ContDiffAt ℝ ∞ e w :=
    contDiffAt_fst.prodMk ((c30rGenuineOriginalSourceDataSmooth D Q p w.2 W.1).comp w contDiffAt_snd)
  have Dc : ContDiffAt ℝ ∞ c30rDataRealD (e w) := by unfold c30rDataRealD; fun_prop
  have Nc : ContDiffAt ℝ ∞ c30rDataDen (e w) := by
    have nz : 1+(e w).1≠0 := W.2.1
    unfold c30rDataDen c30rSourceLambda
    fun_prop (disch:=assumption)
  have smoothL := (Dc.comp w ec).div (Nc.comp w ec) W.2.2.1.ne'
  apply smoothL.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually ((c30rInsideSourceOpen H p).mem_nhds W.1)] with z Z
  change c30rSourceL D Q p z.1 z.2=c30rDataRealD (e z)/c30rDataDen (e z)
  rw [show c30rDataRealD (e z)=actualPhysicalD H Q.a Q.b Q.ψ z.1 (c30rSourceRoom D p z.2) from
    c30rDataRealDEqualsOriginal D Q p z.1 z.2 Z]
  have read : c30rSourceMetric D p z.2 0 0=H.g (c30rSourceRoom D p z.2)
      (H.T (c30rSourceRoom D p z.2)) (H.T (c30rSourceRoom D p z.2)) := by
    change H.g (c30rSourceRoom D p z.2)
      (mfderiv STModel STModel (c30rSourceRoom D p) z.2 (eAxis 0))
      (mfderiv STModel STModel (c30rSourceRoom D p) z.2 (eAxis 0))=_
    rw [c30rSourceClockIsOriginal D p z.2 Z]
  unfold e c30rDataDen c30rSourceL
  change _/(1-c30rSourceLambda z.1*(-H.g (c30rSourceRoom D p z.2)
      (H.T (c30rSourceRoom D p z.2)) (H.T (c30rSourceRoom D p z.2))))=
    _/(1+c30rSourceLambda z.1*c30rSourceMetric D p z.2 0 0)
  rw [read]
  congr 1
  ring

/-- The physical quotient scalar is read at each level of the
unchanged stationary chart, including the true actual graph height. -/
theorem c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s a : ℝ) (y : SpaceModel) :
    letI := H.actualOrbitChartedSpace
    y∈(extChartAt CutModel p).target →
    c30rTod2OriginalStationaryComparisonL D Q s ((extChartAt CutModel p).symm y)=
      c30rSourceL D Q p s (actualAxisRepack.symm (a,y)) := by
  letI := H.actualOrbitChartedSpace
  intro Y
  let z := actualAxisRepack.symm ((0:ℝ),y)
  have Z : c30rInsideSource H p z := by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2∈_
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have tr : actualAxisRepack.symm (a,y)=z+a • eAxis 0 :=
    c30rHeight_shift_of_zero (fun _=>a) y
  have R : c30rSourceL D Q p s z=c30rTod2OriginalStationaryComparisonL D Q s ((extChartAt CutModel p).symm y) := by
    have rr : c30rSourceRoom D p z=(D.product (0,(extChartAt CutModel p).symm y)).val := by
      unfold c30rSourceRoom
      simp only [z,ContinuousLinearEquiv.apply_symm_apply]
    unfold c30rSourceL c30rTod2OriginalStationaryComparisonL c30rGlobalL
    rw [rr]
    rfl
  rw [←R,tr,(c30rTrueSourceScalarFlow D Q p z Z a s).1]

/-- Original f<1 alone opens a jointly continuous comparison L
on the whole closed physical parameter band and original quotient.
There is no chosen filled metric or reference solution in its
definition. -/
theorem c30rTod2_the_unchanged_original_quotient_owns_its_joint_positive_stationary_comparison_scalar
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (raw : ∀ q,c30rOldKillingNormAtBase D q<1) :
    ContinuousOn (fun z : ℝ×C30RBase H=>c30rTod2OriginalStationaryComparisonL D Q z.1 z.2)
      (Icc (0:ℝ) 1×ˢ(univ : Set (C30RBase H))) ∧
    (∀ s∈Icc (0:ℝ) 1,∀ q,0<c30rTod2OriginalStationaryComparisonL D Q s q) := by
  letI := H.actualOrbitChartedSpace
  let R := c30rTod2OriginalStationaryComparisonL D Q
  have near (q : C30RBase H) :
      (extChartAt CutModel q).source∈𝓝 q :=
    (isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q)
  refine ⟨?_,?_⟩
  · rintro ⟨s,q⟩ Z
    let e := extChartAt CutModel q
    let w := c30rBaseOrigin H q
    let E := fun x : ℝ×C30RBase H=>(x.1,actualAxisRepack.symm (0,e x.2))
    have ec : ContinuousAt (e:C30RBase H→SpaceModel) q :=
      (continuousOn_extChartAt (I:=CutModel) q).continuousAt (near q)
    have EX : ContinuousAt E (s,q) := continuousAt_fst.prodMk
      (actualAxisRepack.symm.continuous.continuousAt.comp (continuousAt_const.prodMk (ec.comp continuousAt_snd)))
    have W : (s,w)∈c30rTod5ActualOpenRawSharpRoom D Q q :=
      c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
        D Q q w (c30rBaseOrigin_inside H q) s Z.1 (Or.inr (raw q))
    have sm : ContinuousAt (fun z : ℝ×SpaceTimeModel=>c30rSourceL D Q q z.1 z.2) (E (s,q)) :=
      (c30rTod2_joint_original_source_L_is_smooth_on_the_very_same_physical_parameter_room D Q q (s,w) W).continuousAt
    have C : ContinuousAt (fun x : ℝ×C30RBase H=>c30rSourceL D Q q x.1 (actualAxisRepack.symm (0,e x.2))) (s,q) :=
      sm.comp EX
    apply ContinuousAt.continuousWithinAt
    apply C.congr
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (near q)] with x X
    have er := c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
      D Q q x.1 0 (e x.2) (e.map_source X)
    rw [e.left_inv X] at er
    exact er.symm
  · intro s S q
    have eq :(c30rSourceRoom D q (c30rBaseOrigin H q))=(D.product (0,q)).val :=
      c30rSourceRoom_reads_graph_event D q (fun _=>0)
    have h : c30rOriginalF H (D.product (0,q)).val<1 := by rw [←eq]; exact raw q
    exact c30rTrueGlobalLPositive Q s S _ h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_joint_original_source_L_is_smooth_on_the_very_same_physical_parameter_room
#print axioms EMClassification.Tod4.c30rTod2_the_unchanged_original_quotient_owns_its_joint_positive_stationary_comparison_scalar
