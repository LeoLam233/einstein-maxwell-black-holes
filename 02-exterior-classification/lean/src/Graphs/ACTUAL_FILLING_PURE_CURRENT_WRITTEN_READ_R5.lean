import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_CURRENT_CUTOFF
import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_PHYSICAL_DIVERGENCE_R2
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_TEST_L2_R3

/-! A physical current with no switched component has exactly
the same compact chart divergence as its intrinsic cutoff read.
The zero beyond the chart is proved from the physical support. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]

omit [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_pure_current_density_eq_written_div {A : ActualSpatialMetricAtlas B}
    (W : ActualWrittenSwitchedField A) (zeroE : ∀ p,W.E p=0)
    (p : B) (y : SpaceModel) (hy : y∈(A.chart p).target) :
    actualFillingWrittenDiv (fun i z=>actualHorizontalChartDensity (A.metric p) z * W.J p z i) y=
      actualHorizontalChartDensity (A.metric p) y *
        actualNativeSwitchIntrinsicDensity (A.metric p) (W.left p) (W.right p) (W.E p) (W.J p) y := by
  let h := A.metric p
  let T := (A.chart p).target
  have H (i j : Ix3) := ((A.metricSmooth p i j).contDiffAt ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have J (i : Ix3) := ((W.smoothJ p i).contDiffAt ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have S := ((A.chart p).open_target.eventually_mem hy).mono (W.symMetric p)
  have E := actual_intrinsic_divergence_with_actual_spatial_volume h (W.J p) y
    (A.metricPositive p y hy) H S J
  change actualFillingWrittenDiv (fun i z=>actualHorizontalChartDensity h z * W.J p z i) y=
    _ at E
  rw [E,zeroE p]
  have div0 (h' : SpatialCov2) : actualHorizontalIntrinsicDivergence h' (0 : SpaceModel→Tangent) y=0 := by
    simp [actualHorizontalIntrinsicDivergence,normCutSpatialPartial]
  simp [h,actualNativeSwitchIntrinsicDensity,div0,dot]

set_option maxHeartbeats 1050000 in
theorem actualFilling_actual_pure_cutoff_has_zero_mean
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (W : ActualWrittenSwitchedField A) (zeroE : ∀ p,W.E p=0)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (p : B) (χ : B→ℝ) (C : ContMDiff CutModel 𝓘(ℝ) ∞ χ)
    (K : HasCompactSupport χ) (S : tsupport χ⊆(A.chart p).source) :
    Integrable (W.physicalWeightedAt χ) A.volume ∧
      (∫ x,W.physicalWeightedAt χ x ∂A.volume)=0 := by
  classical
  let e := A.chart p
  let O : Opens SpaceModel := ⟨e.target,e.open_target⟩
  let h := A.metric p
  let ρ := actualHorizontalChartDensity h
  let q := actualFillingWriteCompactChart e χ
  let U := actualFillingCutoffCurrent W he χ C
  let F := fun i z=>ρ z*W.J p z i
  let D := actualFillingWrittenDiv (fun i=>q*F i)
  let J := actualFillingPhysicalChartTest A p D
  have ρC : ContDiffOn ℝ ∞ ρ O := by
    change ContDiffOn ℝ ∞ (fun y=>Real.sqrt ((A.metric p y).det)) e.target
    exact (actualMatrix_det_contDiffOn e.target (A.metric p) (A.metricSmooth p)).sqrt
      (fun y hy=>(A.metricPositive p y hy).ne')
  have FC (i : Ix3) : ContDiffOn ℝ ∞ (F i) O := ρC.mul (W.smoothJ p i)
  have qR := actualFilling_written_compact_chart_same_smooth e (he p) χ C K S
  have qt : tsupport q⊆O := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := qR.2.2.1 hy
    exact e.map_source (S hx)
  have qT : SmoothLocalTest O q := ⟨qR.1,qR.2.1,qt⟩
  have P := actualFilling_written_local_current_compact_cutoff O q F qT FC
  have pd (i : Ix3) := (P i).directional (endUnitAxis i)
  have DC : Continuous D := continuous_finsetSum _ (fun i _=>(pd i).1.continuous)
  have DS : tsupport D⊆tsupport q := by
    apply closure_minimal _ (isClosed_tsupport q)
    intro y hy
    by_contra yz
    apply hy
    change (∑ i,chartDirectional (endUnitAxis i) (q*F i) y)=0
    apply Finset.sum_eq_zero
    intro i _
    apply image_eq_zero_of_notMem_tsupport
    have t : tsupport (q*F i)⊆tsupport q := tsupport_mul_subset_left
    exact fun z=>yz (t (tsupport_fderiv_apply_subset ℝ (endUnitAxis i) z))
  have DK : HasCompactSupport D := qR.2.1.of_isClosed_subset (isClosed_tsupport _) DS
  have Z (b : B) : U.E b=0 := by
    funext z
    change χ ((A.chart b).symm z) • W.E b z=0
    rw [zeroE b]
    simp
  have same (x : B) : W.physicalWeightedAt χ x=J x := by
    by_cases hx : x∈e.source
    · let y := e x
      have hy := e.map_source hx
      have C0 := U.actual_same_intrinsic_scalar x p x ⟨A.memSource x,hx⟩
      have R := actualFilling_pure_current_density_eq_written_div U Z p y hy
      let D' := actualFillingWrittenDiv (fun i z=>ρ z*U.J p z i)
      have R' : D y=D' y := by
        unfold D D' actualFillingWrittenDiv
        apply Finset.sum_congr rfl
        intro i _
        have E : (q*F i)=ᶠ[𝓝 y] (fun z=>ρ z*U.J p z i) := by
          filter_upwards [qR.2.2.2 y hy] with z hz
          change q z*(ρ z*W.J p z i)=ρ z*(χ (e.symm z)*W.J p z i)
          change q z=χ (e.symm z) at hz
          rw [hz]
          ring
        exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) E.fderiv_eq
      have r₀ : ρ y≠0 := (Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne'
      rw [←actualFilling_actual_cutoff_current_intrinsic_read W he χ C,ActualWrittenSwitchedField.readIntrinsic,C0]
      change actualNativeSwitchIntrinsicDensity (A.metric p) (U.left p) (U.right p) (U.E p) (U.J p) y=J x
      have j : J x=D y/ρ y := piecewise_eq_of_mem _ _ _ hx
      rw [j,R',show D' y=ρ y*actualNativeSwitchIntrinsicDensity (A.metric p) (U.left p)
        (U.right p) (U.E p) (U.J p) y from R]
      field_simp [r₀]
    · have t : x∉tsupport χ := fun h=>hx (S h)
      let w := A.chart x
      have wT : w x∈w.target := w.map_source (A.memSource x)
      have D : Tendsto w.symm (𝓝 (w x)) (𝓝 x) := by
        have c := w.continuousOn_symm.continuousAt (w.open_target.mem_nhds wT)
        change Tendsto w.symm (𝓝 (w x)) (𝓝 (w.symm (w x))) at c
        rwa [w.left_inv (A.memSource x)] at c
      have qz0 : χ=ᶠ[𝓝 x] (fun _=>0) :=
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem t).mono
          (fun z hz=>image_eq_zero_of_notMem_tsupport hz)
      have qz : (χ∘w.symm)=ᶠ[𝓝 (w x)] (fun _=>0) := qz0.comp_tendsto D
      have z (i : Ix3) : normCutSpatialPartial (χ∘w.symm) (w x) i=0 := by
        unfold normCutSpatialPartial
        rw [qz.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) (w x)).fderiv,zero_apply]
      have j : J x=0 := piecewise_eq_of_notMem _ _ _ hx
      unfold ActualWrittenSwitchedField.physicalWeightedAt
      rw [j,image_eq_zero_of_notMem_tsupport t]
      simp [w,z,dot]
  have I : MemLp J 2 A.volume := actualFilling_physical_compact_probe_memLp A p D DC DK (DS.trans qt)
  have Il : Integrable J A.volume := memLp_one_iff_integrable.mp (I.mono_exponent (by norm_num))
  refine ⟨Il.congr (Eventually.of_forall (fun x=>(same x).symm)),?_⟩
  rw [show W.physicalWeightedAt χ=J from funext same]
  exact actualFilling_true_compact_divergence_in_original_volume A p O Subset.rfl q F qT FC

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_pure_current_density_eq_written_div
#print axioms EMClassification.Tod4.actualFilling_actual_pure_cutoff_has_zero_mean