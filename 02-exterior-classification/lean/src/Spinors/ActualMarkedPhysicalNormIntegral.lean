import integration_tod3.SpinActualMarkedLocalTests

/-! The genuine spin fiber norm and the original Riemannian volume
give a single physical norm integral. Inserting an arbitrary smooth
compact native test computes that very integral, with exactly the
metric density and the pulled physical weight of the same chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry MeasureTheory
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem squaredNorm_writtenSection (F : ActualC30RMarkedSpinLift A)
    (s : ∀ x,F.PhysicalFiber x) (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) :
    F.squaredNorm (s ((A.chart p).symm y))=sqSpin (F.writtenSection s p y) := by
  unfold writtenSection
  rw [dite_eq_left hy]
  let c : WrittenChart A ((A.chart p).symm y) := ⟨p,(A.chart p).map_target hy⟩
  exact F.squaredNorm_same_true_frame c _

theorem squaredNorm_realZero (F : ActualC30RMarkedSpinLift A) (x : M) :
    F.squaredNorm (F.realZero x)=0 := by
  let c : WrittenChart A x := ⟨x,A.memSource x⟩
  calc
    _=sqSpin (F.read c (F.realZero x)) := F.squaredNorm_same_true_frame c _
    _=sqSpin 0 := congrArg sqSpin (F.read_realZero c)
    _=_ := by simp [sqSpin,hRe]

theorem written_spin_sqNorm_continuousOn
    {E : Type*} [TopologicalSpace E] {U : Set E} (w : E→Spin)
    (C : ∀ i,ContinuousOn (fun y=>w y i) U) :
    ContinuousOn (fun y=>sqSpin (w y)) U := by
  have re (i : Fin 2) : ContinuousOn (fun y=>(w y i).re) U :=
    Complex.continuous_re.comp_continuousOn (C i)
  have im (i : Fin 2) : ContinuousOn (fun y=>(w y i).im) U :=
    Complex.continuous_im.comp_continuousOn (C i)
  unfold sqSpin hRe
  exact (((re 0).mul (re 0)).add ((im 0).mul (im 0))).add
    (((re 1).mul (re 1)).add ((im 1).mul (im 1)))

theorem physical_squaredNorm_continuous_from_native_tests
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    (C : ∀ p i,ContinuousOn (fun y=>F.writtenSection s p y i) (A.chart p).target) :
    Continuous (fun x=>F.squaredNorm (s x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let E := A.chart x
  have hx := A.memSource x
  let v := fun w=>sqSpin (F.writtenSection s x w)
  have V : ContinuousAt v (E x) :=
    (written_spin_sqNorm_continuousOn _ (C x) _ (E.map_source hx)).continuousAt
      (E.open_target.mem_nhds (E.map_source hx))
  have Eq : (fun y=>F.squaredNorm (s y))=ᶠ[𝓝 x](v ∘ E) := by
    filter_upwards [E.open_source.eventually_mem hx] with y hy
    have R := F.squaredNorm_writtenSection s x (E y) (E.map_source hy)
    change F.squaredNorm (s (E.symm (E y)))=sqSpin (F.writtenSection s x (E y)) at R
    rwa [E.left_inv hy] at R
  exact (V.comp (E.continuousOn.continuousAt (E.open_source.mem_nhds hx))).congr Eq.symm

theorem global_weighted_norm_integral_of_physical_inserted_test
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (F : ActualC30RMarkedSpinLift A) (p : M) (z : SpaceModel→Spin)
    (trans : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source))
    (smooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>z y i) (A.chart p).target)
    (compact : IsCompact (tsupport z)) (inTarget : tsupport z⊆(A.chart p).target)
    (w : M→ℝ) (wm : Measurable w) :
    (∫ x,F.squaredNorm (F.testInsertedFromRealChart p z x)*w x ∂A.volume)=
      ∫ y in (A.chart p).target,
        actualHorizontalChartDensity (A.metric p) y*(sqSpin (z y)*w ((A.chart p).symm y)) := by
  let S := F.testInsertedFromRealChart p z
  let E := A.chart p
  let P := fun x=>F.squaredNorm (S x)*w x
  have C := F.actual_arbitrary_compact_chart_test_extends_as_smooth_physical_spinor
    p z trans smooth compact inTarget
  have measurable : Measurable P :=
    (F.physical_squaredNorm_continuous_from_native_tests S (fun q i=>(C q i).continuousOn)).measurable.mul wm
  have supp (x : M) (h : x∉E.source) : P x=0 := by
    unfold P S testInsertedFromRealChart
    rw [dite_eq_right h,F.squaredNorm_realZero,zero_mul]
  have eq : P=E.source.indicator P := by
    funext x
    by_cases h : x∈E.source
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,supp x h]
  change (∫ x,P x ∂A.volume)=_
  calc
    _=(∫ x,E.source.indicator P x ∂A.volume) :=
      congrArg (fun f : M→ℝ=>∫ x,f x ∂A.volume) eq
    _=(∫ x in E.source,P x ∂A.volume) := integral_indicator E.open_source.measurableSet
    _=∫ y in E.target,actualHorizontalChartDensity (A.metric p) y*P (E.symm y) := by
      rw [A.volume_chart_integral p E.open_source.measurableSet Subset.rfl P measurable,E.image_source_eq_target]
    _=_ := by
      apply setIntegral_congr_fun E.open_target.measurableSet
      intro y hy
      unfold P
      have H := F.squaredNorm_writtenSection S p y hy
      rw [F.inserted_test_reads_in_original_chart p z hy] at H
      exact congrArg (fun a : ℝ=>actualHorizontalChartDensity (A.metric p) y*(a*w (E.symm y))) H

#print axioms squaredNorm_writtenSection
#print axioms physical_squaredNorm_continuous_from_native_tests
#print axioms global_weighted_norm_integral_of_physical_inserted_test
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
