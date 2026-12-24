import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_EXHAUSTION_HEIGHTS_AND_PHYSICAL_LAPSES_GLUE_ONE_GLOBAL_SMOOTH_MAXIMAL_GRAPH_WITH_THEIR_ORIGINAL_POINTWISE_BOUNDS_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_ORIGINAL_STATIONARY_JET_LIMIT_PAYS_THE_SAME_UNPROJECTED_RESIDUAL_OF_ITS_OWN_COMPACT_HEIGHT_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GLOBAL_PRESSURE_FROM_FINITE_CORES_R4

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix
open Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

def actualFillingCenteredNativePressure (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (v : SpaceModel→ℝ) : ℝ :=
  stationaryGraphPressure (D.metricAt s p)
    (fun z i=>chartDirectional (endUnitAxis i) v (actualAxisRepack z).2)
    (actualFillingNativeADMRead p (A.chart p p))

def actualFillingCenteredNativeLapse (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (v : SpaceModel→ℝ) : ℝ :=
  (Real.sqrt (actualFillingCenteredNativePressure A D s p v))⁻¹

def actualFillingCenteredNativeMaximalJet (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (v : SpaceModel→ℝ) : Prop :=
  let y := A.chart p p
  let G := D.metricAt s p
  0<actualFillingCenteredNativePressure A D s p v∧
    actualGraphTiltedWrittenJetResidual (fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ)
      (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay v y) (graphCoreHessian v y)=0

private theorem actualFilling_centered_original_pressure_is_a_germ_read
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (u v : SpaceModel→ℝ) (eq : u=ᶠ[𝓝 (A.chart p p)]v) :
    actualFillingCenteredNativePressure A D s p u=actualFillingCenteredNativePressure A D s p v := by
  unfold actualFillingCenteredNativePressure stationaryGraphPressure
  simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply,chartDirectional,eq.fderiv_eq]

private theorem actualFilling_centered_original_jet_and_second_jet_are_germ_reads
    (u v : SpaceModel→ℝ) (y : SpaceModel) (E : u=ᶠ[𝓝 y]v) :
    actualGraphFullJetDisplay u y=actualGraphFullJetDisplay v y∧ graphCoreHessian u y=graphCoreHessian v y := by
  constructor
  · simp only [actualGraphFullJetDisplay,E.eq_of_nhds,E.fderiv_eq]
  · obtain ⟨W,Wu,Wo,yW⟩ := mem_nhds_iff.mp (show {x|u x=v x}∈𝓝 y from E)
    have D (j : Ix3) : graphDir (endUnitAxis j) u=ᶠ[𝓝 y]graphDir (endUnitAxis j) v := by
      filter_upwards [Wo.eventually_mem yW] with x X
      have F : u=ᶠ[𝓝 x]v := (Wo.eventually_mem X).mono (fun _ Y=>Wu Y)
      change fderiv ℝ u x (endUnitAxis j)=fderiv ℝ v x (endUnitAxis j)
      rw [F.fderiv_eq]
    funext i j
    change fderiv ℝ (graphDir (endUnitAxis j) u) y (endUnitAxis i)=
      fderiv ℝ (graphDir (endUnitAxis j) v) y (endUnitAxis i)
    rw [(D j).fderiv_eq]

set_option maxHeartbeats 9500000 in
/-- Test the positive pressure at each genuine chart center;
covariance of the unnormalized conormal gives the same actual
pressure at every admissible writing of every point. This uses
no already chosen lapse or previously registered solution. -/
theorem actualFilling_original_centered_pressure_positivity_registers_the_same_stationary_height_in_every_physical_chart
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ p,0<actualFillingCenteredNativePressure A D s p (u∘(A.chart p).symm)) :
    D.pressureAdmissible s u := by
  intro b y Y
  let x := (A.chart b).symm y
  let z := A.chart x x
  have Xb : x∈(A.chart b).source := (A.chart b).map_target Y
  have Xx : x∈(A.chart x).source := A.memSource x
  have eq : A.chart b x=y := (A.chart b).right_inv Y
  have Z : z∈(A.chart x).target := (A.chart x).map_source Xx
  let J := actualSpatialJacobian (A.transition b x) y
  let M := actualFillingStationaryBlock J
  let G := D.metricAt s
  let a := actualFillingNativeGraphSlope A u
  let r : B→SpaceModel→SpaceTimeModel := actualFillingNativeADMRead
  have metric :
      G b (r b y)=M.transpose*G x (r x z)*M := by
    have h := D.same_metric_overlap s b x x ⟨Xb,Xx⟩
    change G b (r b (A.chart b x))=_
      at h
    simpa only [eq,J,M] using h
  have p :
      a b (r b y)=J.transpose.mulVec (a x (r x z)) := by
    have h := actualFilling_native_graph_slope_same_C2_chart_covector A u r
      (fun p y _=>by simp only [r,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]) C
      b x x ⟨Xb,Xx⟩
    change a b (r b (A.chart b x))= (actualSpatialJacobian (A.transition b x) (A.chart b x)).transpose.mulVec
        (a x (r x z)) at h
    rw [eq] at h
    exact h
  have gb := actualFilling_native_ADM_metric_same_negative_and_symmetric D s b y Y
  have gx := actualFilling_native_ADM_metric_same_negative_and_symmetric D s x z Z
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro H
    have E : (G b (r b y)).det<0 := gb.1
    simp only [metric,Matrix.det_mul,Matrix.det_transpose,M,
      actualFilling_stationary_block_determinant,H,zero_mul,mul_zero] at E
    exact (lt_irrefl _ E)
  change 0<stationaryGraphPressure (G b) (a b) (r b y)
  rw [actualFilling_true_written_pressure_covariance_without_sign
    J (G x) (G b) (a x) (a b) (r x z) (r b y) jU
    (isUnit_iff_ne_zero.mpr gx.1.ne) gx.2 gb.2 metric p]
  exact P x

set_option maxHeartbeats 20000000 in
/-- Closing the compact/exhaustion continuation on a fixed
stationary atlas. The local compactness supplied by the genuine
tilted roots and their positive lapse gives the actual smooth
global graph, with the chosen normalization and its original,
non-projected nonlinear equation. The local pressures and lapse
are the literal entries of the same ADM metric, not two
arbitrary scalar patch outputs. -/
theorem actualFilling_a_diagonal_of_its_real_native_maximal_graphs_closes_the_same_normalized_unprojected_equation
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (native : ∀ p,extChartAt CutModel p=(A.chart p).toPartialEquiv)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (s : ℝ) (x₀ : B) (P : ℕ→Set B) (Po : ∀ k,IsOpen (P k)) (cover : ∀ x,∃ k,x∈P k)
    (sᵢ : ℕ→ℝ) (u : ℕ→B→ℝ) (normalized : ∀ n,u n x₀=0)
    (m : ℕ→B→ℝ) (m₀ : B→ℝ) :
    let N := fun n x=>actualFillingCenteredNativeLapse A D (sᵢ n) x (u n∘(A.chart x).symm)
    let L := actualFillingCenteredNativeLapse A D s
    let law := actualFillingCenteredNativeMaximalJet A D s
    (∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→
      ∃ (t : ℕ→ℕ) (w : B→ℝ),StrictMono t∧ContMDiffOn CutModel 𝓘(ℝ) ∞ w (P k)∧
        ∀ x∈P k,law x (w∘(A.chart x).symm)∧
          Tendsto (fun n=>(u (r (t n)) x,N (r (t n)) x)) atTop
            (𝓝 (w x,L x (w∘(A.chart x).symm))))→
    (∀ k,∃ e>0,∀ᶠ n in atTop,∀ x∈P k,e≤N n x)→
    (∀ x,∀ᶠ n in atTop,N n x≤m n x)→
    (∀ x,Tendsto (fun n=>m n x) atTop (𝓝 (m₀ x)))→
    ∃ (r : ℕ→ℕ) (w : B→ℝ),StrictMono r∧
      ContMDiff CutModel 𝓘(ℝ) ∞ w∧w x₀=0∧D.pressureAdmissible s w∧
      actualFillingCompactADMPhysicalResidual A D s w=0∧
      ∀ x,0<L x (w∘(A.chart x).symm)∧L x (w∘(A.chart x).symm)≤m₀ x∧
        Tendsto (fun n=>(u (r n) x,N (r n) x)) atTop (𝓝 (w x,L x (w∘(A.chart x).symm))) := by
  intro N L law rooms lower upper upperL
  have eq (x : B) (w : B→ℝ) :
      w∘(extChartAt CutModel x).symm=w∘(A.chart x).symm := by
    rw [native x]
    rfl
  have LG (x : B) (v w : SpaceModel→ℝ)
      (E : v=ᶠ[𝓝 ((extChartAt CutModel x) x)]w) : L x v=L x w := by
    rw [native x] at E
    exact congrArg (fun a : ℝ=>(Real.sqrt a)⁻¹)
      (actualFilling_centered_original_pressure_is_a_germ_read A D s x v w E)
  have EQ (x : B) (v w : SpaceModel→ℝ)
      (E : v=ᶠ[𝓝 ((extChartAt CutModel x) x)]w) : law x w→law x v := by
    intro W
    rw [native x] at E
    have C := actualFilling_centered_original_pressure_is_a_germ_read A D s x v w E
    obtain ⟨H,J⟩ := actualFilling_centered_original_jet_and_second_jet_are_germ_reads v w (A.chart x x) E
    simpa only [law,actualFillingCenteredNativeMaximalJet,C,H,J] using W
  obtain ⟨r,w,rr,wS,Z⟩ :=
    actualGraph_one_stationary_diagonal_gives_the_same_smooth_global_height_and_its_actual_lapse_with_both_bounds
      P Po cover u N m m₀ L law LG EQ (by simpa only [eq] using rooms) lower upper upperL
  have lookup (x : B) :
      law x (w∘(A.chart x).symm)∧0<L x (w∘(A.chart x).symm)∧
        L x (w∘(A.chart x).symm)≤m₀ x∧
        Tendsto (fun n=>(u (r n) x,N (r n) x)) atTop (𝓝 (w x,L x (w∘(A.chart x).symm))) := by
    simpa only [eq] using Z x
  have conv0 : Tendsto (fun n=>u (r n) x₀) atTop (𝓝 (w x₀)) :=
    continuous_fst.continuousAt.tendsto.comp (lookup x₀).2.2.2
  have w₀ : w x₀=0 := tendsto_nhds_unique conv0
    (by simpa only [normalized] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)))
  have C (p : B) : ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp ((wS.of_le (by simp)).comp_contMDiffOn ((he p).of_le (by simp)))
  have pr := actualFilling_original_centered_pressure_positivity_registers_the_same_stationary_height_in_every_physical_chart
    A D s w C (fun p=>(lookup p).1.1)
  have z := (actualFilling_same_admissible_stationary_height_has_its_unprojected_compact_zero_iff_native_full_jet_zero
    A D s w C pr).2 (fun p=>(lookup p).1.2)
  exact ⟨r,w,rr,wS,w₀,pr,z,fun x=>(lookup x).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_original_centered_pressure_positivity_registers_the_same_stationary_height_in_every_physical_chart
#print axioms EMClassification.Tod4.actualFilling_a_diagonal_of_its_real_native_maximal_graphs_closes_the_same_normalized_unprojected_equation
