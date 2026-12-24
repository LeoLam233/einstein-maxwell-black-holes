import C30RTod5TheSameUncutOldMaximalLimitPaysItsActualAdaptedNormalDivergenceInEveryRealSpatialChartAndEveryPositivePhysicalClock
import C30RTod5TheTrueFixedPhysicalMetricNormalizationKeepsTheOriginalMaximalGraphWithItsSameNormalizedUnitNormalR2
import C30RTod5TheActualTiltedGraphUsesItsExactReversePhysicalReaderToInheritTheOldMaximalEquationAndFutureNormalR3
import C30RTod5TheSameNonstationaryTiltedPhysicalGraphNormalIsSmoothOnItsTruePositivePressureRoomR2
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.Recovery
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem samePhysicalWriteMetricConstantFactor (G:Cov2)(c:ℝ)(x u v:E):
    chartB (fun z=>c • G z) x u v=c*chartB G x u v:=by
  simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A moving angular receiving room, stationary logarithmic zoom or
genuine regular signed positive face may use the same original old
surface. Its native zero-gauge normal is obtained from the actual
product's inverse on the same event, then measured in its true local
metric units, without a new stationary or local graph equation. -/
theorem c30rTod5_the_true_original_event_of_the_same_uncut_old_maximal_section_pays_its_own_smooth_normal_and_zero_gauge_in_any_actual_moving_writer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(X:E→H.actualOutsideOpen)(G:Cov2)(h:V→ℝ)(b:ℝ)(bp:0<b)
    (U:Set V)(W:Set E)(Uo:IsOpen U)(Wo:IsOpen W):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let j:=actualGraphTiltedRepackImmersion h
    let p:=actualGraphVerticalPhysicalSlope h
    let n:=fun x=>stationaryGraphNormalCoord G p (j x)
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    ContMDiffOn NativeSpaceTimeModel STModel ∞ X W→
    ContDiffOn ℝ ∞ h U→MapsTo j U W→
    (∀x∈U,∃q:Q,X (j x)=N.product (u q,q))→
    EqOn G (fun z=>b^2 • restMassActualNativeSpacetimeTensorPull (fun w=>(X w).val) H.g z) W→
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
    (∀z∈W,(G z).det≠0)→(∀z∈W,(G z).transpose=G z)→
    (∀x∈U,∀a:E,chartB G (j x) a a<0→∀v:E,chartB G (j x) a v=0→v≠0→0<chartB G (j x) v v)→
    (∀x∈U,chartB G (j x) (eAxis 0) (eAxis 0)<0)→
    ContDiffOn ℝ ∞ n U ∧
    ∀x∈U,0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
      (∀w,chartB G (j x) (n x) (fderiv ℝ j x w)=0) ∧
      actualGraphImmersionMaximalGauge G j n x=0 ∧
      chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro j p n us law real hs toW same phys Gs Gd Gy lor tim
  let P:=restMassActualOriginalGraphGlobalProduct N.product u
  obtain ⟨Ps,Pi⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways N.product u us
    N.productSmooth N.productInverseSmooth
  let X₀:=fun w:E=>(X w).val
  let q:=fun w:E=>(P.symm (X w)).2
  have qs:ContMDiffOn NativeSpaceTimeModel CutModel ∞ q W:=(contMDiff_snd.comp Pi).comp_contMDiffOn real
  have jS:ContDiffOn ℝ ∞ j U:=actualAxisRepack.symm.contDiff.comp_contDiffOn (hs.prodMk contDiffOn_id)
  have all(x:V)(xU:x∈U):0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
      (∀w,chartB G (j x) (n x) (fderiv ℝ j x w)=0) ∧
      actualGraphImmersionMaximalGauge G j n x=0 ∧
      chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0:=by
    let z:=j x
    let e:=chartAt SpaceModel (q z)
    let O:=restActualGraphProjection ⁻¹' e.target
    let W₁:=W∩q ⁻¹' e.source
    have zW:z∈W:=toW xU
    have z₁:z∈W₁:=⟨zW,mem_chart_source SpaceModel (q z)⟩
    have W₁o:IsOpen W₁:=qs.continuousOn.isOpen_inter_preimage Wo e.open_source
    have es:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source:=
      contMDiffOn_chart (I:=CutModel) (n:=∞) (x:=q z)
    have ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target:=
      contMDiffOn_chart_symm (I:=CutModel) (n:=∞) (x:=q z)
    let Y:=restMassActualProductChartRead P e 1
    let Y₀:=fun w:E=>(Y w).val
    let A₀:=restMassActualNativeSpacetimeTensorPull Y₀ H.g
    let A:=fun w:E=>b^2 • A₀ w
    let F:=restMassActualProductChartWrite P e 1 ∘ X
    let R:=restActualGraphProjection ∘ F ∘ j
    let j₀:=restTimeWrittenSlice (0:ℝ)
    let y:=R x
    obtain ⟨Oo,As,Ay,Ad,sp,zero⟩:=
      c30rTod5_every_true_rechart_and_positive_rescaling_of_the_same_original_old_maximal_limit_pays_its_actual_adapted_normal_divergence
        N Qe u e 1 zero_lt_one us law es ei
    have fs:ContDiffOn ℝ ∞ F W₁:=contMDiffOn_iff_contDiffOn.mp
      ((rest_mass_actual_product_chart_write_smooth P e 1 Pi es).comp (real.mono inter_subset_left) (fun _ w=>w.2))
    have toO(w:E)(w₁:w∈W₁):F w∈O:=by
      change restActualGraphProjection (restMassActualProductChartWrite P e 1 (X w))∈e.target
      unfold restMassActualProductChartWrite
      rw [rest_actual_graph_projection_slice]
      exact e.map_source w₁.2
    have read:EqOn X₀ (Y₀∘F) W₁:=by
      intro w w₁
      exact congrArg Subtype.val ((rest_mass_actual_product_chart_write_read_exact P e 1 one_ne_zero (X w) w₁.2).symm)
    have ys:ContMDiffOn NativeSpaceTimeModel STModel ∞ Y₀ O:=
      (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
        (rest_mass_actual_product_chart_read_smooth P e 1 Ps ei)
    have iso:WrittenIsometryAt G A F z:=by
      refine ⟨(fs.contDiffAt (W₁o.mem_nhds z₁)).of_le (by simp),?_⟩
      filter_upwards [W₁o.eventually_mem z₁] with w w₁
      intro a c
      have df:DifferentiableAt ℝ F w:=(fs.contDiffAt (W₁o.mem_nhds w₁)).differentiableAt (by simp)
      have oldD:MDifferentiableAt NativeSpaceTimeModel STModel Y₀ (F w):=
        (ys.contMDiffAt (Oo.mem_nhds (toO w w₁))).mdifferentiableAt (by simp)
      have eq:X₀=ᶠ[𝓝 w](Y₀∘F):=(W₁o.eventually_mem w₁).mono (fun k K=>read K)
      have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
        Y₀ X₀ H.g F w df oldD eq
      change restMassActualNativeSpacetimeTensorPull X₀ H.g w=actualCoordinatePull F A₀ w at pull
      calc
        _=b^2*chartB A₀ (F w) (fderiv ℝ F w a) (fderiv ℝ F w c):=
          samePhysicalWriteMetricConstantFactor A₀ (b^2) (F w) _ _
        _=b^2*chartB (actualCoordinatePull F A₀) w a c:=congrArg (fun s:ℝ=>b^2*s)
          (rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F A₀ w df a c).symm
        _=b^2*chartB (restMassActualNativeSpacetimeTensorPull X₀ H.g) w a c:=by
          simp only [chartB_eval,←pull]
        _=chartB G w a c:=by
          have eq:=samePhysicalWriteMetricConstantFactor
            (restMassActualNativeSpacetimeTensorPull X₀ H.g) (b^2) w a c
          have H: G w=b^2 • restMassActualNativeSpacetimeTensorPull X₀ H.g w:=phys w₁.1
          simpa only [chartB_eval,H,Matrix.smul_apply,smul_eq_mul] using eq.symm
    have atGraph:EqOn (F∘j) (j₀∘R) U:=by
      intro w wU
      obtain ⟨q',event⟩:=same w wU
      have sp:P (0,q')=X (j w):=by
        rw [event];change N.product (0+u q',q')=_;rw [zero_add]
      have coord:P.symm (X (j w))=(0,q'):=by rw [←sp,P.symm_apply_apply]
      have p₀:F (j w)=j₀ (e q'):=by
        unfold F restMassActualProductChartWrite
        rw [Function.comp_apply,coord]
        simp [j₀]
      rw [Function.comp_apply,Function.comp_apply,p₀]
      change j₀ (e q')=j₀ (restActualGraphProjection (F (j w)))
      rw [p₀]
      congr 1
      exact (rest_actual_graph_projection_slice 0 (e q')).symm
    have rx:ContDiffAt ℝ 2 R x:=
      (restActualGraphProjection.contDiff.contDiffAt.comp x
        ((fs.contDiffAt (W₁o.mem_nhds z₁)).comp x (jS.contDiffAt (Uo.mem_nhds xU)))).of_le (by simp)
    have samePoint:F z=j₀ y:=atGraph xU
    have Y₁:j₀ y∈O:=samePoint ▸ toO z z₁
    have yt:y∈e.target:=by
      change restActualGraphProjection (j₀ y)∈e.target at Y₁
      rw [rest_actual_graph_projection_slice] at Y₁
      exact Y₁
    have jto:MapsTo j₀ e.target O:=fun w wT=>by
      change restActualGraphProjection (j₀ w)∈e.target
      rw [rest_actual_graph_projection_slice]
      exact wT
    obtain ⟨_,normal⟩:=c30rTod5_the_actual_adapted_horizontal_old_section_with_zero_normal_divergence_has_its_same_smooth_future_normal_and_zero_geometric_gauge
      A₀ e.target O e.open_target Oo As Ad (fun w _=>Ay w) sp jto zero
    let n₀:=restMassTrueGraphNormal A₀∘j₀
    let N₀:=fun w=>b⁻¹ • n₀ w
    have gs:MetricJetAt A₀ (j₀ y):=fun i k=>
      ((As i k).contDiffAt (Oo.mem_nhds (jto yt))).differentiableAt (by simp)
    have old:=normal y yt
    have len:=c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal
      A₀ j₀ n₀ y b bp (isUnit_iff_ne_zero.mpr (Ad _ (jto yt)).ne) gs
      (isUnit_iff_ne_zero.mpr old.2.2.2.1.ne')
    have ss:∀i k,ContDiffOn ℝ ∞ (fun w=>A w i k) O:=by
      intro i k
      simpa only [A,Matrix.smul_apply,smul_eq_mul] using (contDiffOn_const (c:=b^2)).mul (As i k)
    have dd(w:E)(wO:w∈O):(A w).det≠0:=by
      change (b^2 • A₀ w).det≠0
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ bp.ne')) (Ad w wO).ne
    have sy(w:E)(_wO:w∈O):(A w).transpose=A w:=by
      change (b^2 • A₀ w).transpose=_
      rw [Matrix.transpose_smul,Ay]
    have nn:chartB A (j₀ y) (N₀ y) (eAxis 0)≠0:=by
      rw [show chartB A (j₀ y) (N₀ y) (eAxis 0)=b^2*chartB A₀ (j₀ y) (N₀ y) (eAxis 0)
        from samePhysicalWriteMetricConstantFactor A₀ (b^2) _ _ _]
      simp only [N₀,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ bp.ne') (mul_ne_zero (inv_ne_zero bp.ne') old.2.2.1.ne)
    have detH:(actualGraphImmersionNativeH A j₀ y).det≠0:=by
      have e:actualGraphImmersionNativeH A j₀ y=b^2 • actualGraphImmersionNativeH A₀ j₀ y:=by
        ext i k
        unfold actualGraphImmersionNativeH immersionMetric
        rw [samePhysicalWriteMetricConstantFactor A₀ (b^2)]
        rfl
      rw [e,Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ bp.ne')) old.2.2.2.1.ne'
    obtain ⟨pr,un,ort,time,g⟩:=
      c30rTod5_the_same_physical_tilted_old_section_owns_its_unaltered_geometric_maximality_and_genuine_future_unit_normal
        G A F R h N₀ x W O Wo Oo Gs ss Gd dd Gy sy (hs.contDiffAt (Uo.mem_nhds xU)) rx
        zW (jto yt) iso ((Uo.eventually_mem xU).mono (fun w wU=>atGraph wU)) (lor x xU) (tim x xU)
        (len.1.trans old.1) (fun w=>((len.2.1 w).trans (by rw [old.2.1 w,mul_zero])))
        nn detH (len.2.2.trans (by rw [old.2.2.2.2,mul_zero]))
    exact ⟨pr,un,ort,g,tim x xU,time⟩
  exact ⟨c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
    G h U W Uo hs Gs Gd toW (fun x X=>(all x X).1),all⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_original_event_of_the_same_uncut_old_maximal_section_pays_its_own_smooth_normal_and_zero_gauge_in_any_actual_moving_writer
