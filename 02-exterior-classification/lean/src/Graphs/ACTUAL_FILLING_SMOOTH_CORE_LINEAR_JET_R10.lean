import TOD4_GRAPH_ACTUAL_FILLING_GLOBAL_VARIATIONAL_SLOTS_R6
import TOD4_GRAPH_WEAK_COMPLETION_R2

/-! The smooth normalized trial heights and their true chart
gradients form a genuine linear core before Hilbert closure.
No unrelated weak gradient can enter that core. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B]
  [Fintype ι]

def actualFillingSmoothMeanZeroCore (μ : Measure B) [IsFiniteMeasure μ] [CompactSpace B] :
    Submodule ℝ (B→ℝ) where
  carrier := {u | ContMDiff CutModel 𝓘(ℝ) ∞ u ∧ (∫ x,u x ∂μ)=0}
  zero_mem' := by
    exact ⟨contMDiff_const,integral_zero _ _⟩
  add_mem' := by
    intro u v U V
    refine ⟨U.1.add V.1,?_⟩
    change (∫ x,u x+v x ∂μ)=0
    have iU := U.1.continuous.integrable_of_hasCompactSupport
      (μ:=μ) (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    have iV := V.1.continuous.integrable_of_hasCompactSupport
      (μ:=μ) (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    rw [integral_add iU iV,
      U.2,V.2,add_zero]
  smul_mem' := by
    intro r u U
    refine ⟨contMDiff_const.mul U.1,?_⟩
    change (∫ x,r*u x ∂μ)=0
    rw [integral_const_mul,U.2,mul_zero]

omit [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B] in
theorem actualFilling_written_scalar_smooth_on_same_chart
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) :
    ContDiffOn ℝ ∞ (u∘e.symm) e.target :=
  contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn he)

omit [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B] in
theorem actualFilling_chartGradient_add
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (u v : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v)
    (x : B) (i : Ix3) :
    actualFillingChartGradient e (u+v) x i=
      actualFillingChartGradient e u x i+actualFillingChartGradient e v x i := by
  unfold actualFillingChartGradient
  by_cases hx : x∈e.source
  · simp only [ite_eq_left hx]
    have tx := e.open_target.mem_nhds (e.map_source hx)
    have p := ((actualFilling_written_scalar_smooth_on_same_chart e he u U).contDiffAt tx).differentiableAt (by simp)
    have q := ((actualFilling_written_scalar_smooth_on_same_chart e he v V).contDiffAt tx).differentiableAt (by simp)
    change fderiv ℝ ((u∘e.symm)+(v∘e.symm)) (e x) (endUnitAxis i)=_
    rw [fderiv_add p q]
    rfl
  · simp only [ite_eq_right hx,zero_add]

omit [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B] in
theorem actualFilling_chartGradient_smul
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u)
    (r : ℝ) (x : B) (i : Ix3) :
    actualFillingChartGradient e (r • u) x i=r*actualFillingChartGradient e u x i := by
  unfold actualFillingChartGradient
  by_cases hx : x∈e.source
  · simp only [ite_eq_left hx]
    have tx := e.open_target.mem_nhds (e.map_source hx)
    have p := ((actualFilling_written_scalar_smooth_on_same_chart e he u U).contDiffAt tx).differentiableAt (by simp)
    change fderiv ℝ (fun y=>r*(u∘e.symm) y) (e x) (endUnitAxis i)=_
    rw [(p.hasFDerivAt.const_mul r).fderiv]
    rfl
  · simp only [ite_eq_right hx,mul_zero]

omit [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B] in
theorem actualFilling_same_weightedGradient_continuous
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (βC : ∀ i,Continuous (β i))
    (βS : ∀ i,tsupport (β i)⊆(e i).source)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) :
    Continuous (actualFillingWeightedGradient e β u) := by
  unfold actualFillingWeightedGradient
  apply (PiLp.continuous_toLp 2 (fun _ : ι×Ix3=>ℝ)).comp
  apply continuous_pi
  rintro ⟨i,j⟩
  change Continuous (fun x=>β i x*actualFillingChartGradient (e i) u x j)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x∈(e i).source
  · let w := fun x=>chartDirectional (endUnitAxis j) (u∘(e i).symm) ((e i) x)
    have H := (actualFilling_written_scalar_smooth_on_same_chart (e i) (he i) u U).of_le
      (show (1:WithTop ENat)≤∞ by simp)
    have wC : ContinuousOn w (e i).source := (H.continuousOn_fderiv_of_isOpen (e i).open_target
      (by norm_num) |>.clm_apply (continuousOn_const (c:=endUnitAxis j))).comp
        (e i).continuousOn (fun _ h=>(e i).map_source h)
    have P := ((βC i).continuousAt).mul (wC.continuousAt ((e i).open_source.mem_nhds hx))
    apply P.congr
    have nb : ∀ᶠ y in 𝓝 x,y∈(e i).source := (e i).open_source.mem_nhds hx
    exact nb.mono (fun y hy=>by simp only [Pi.mul_apply,w,actualFillingChartGradient,ite_eq_left hy])
  · have H : x∈(tsupport (β i))ᶜ := fun z=>hx (βS i z)
    have nb : ∀ᶠ y in 𝓝 x,y∉tsupport (β i) := (isClosed_tsupport _).isOpen_compl.mem_nhds H
    have E : (fun y=>β i y*actualFillingChartGradient (e i) u y j)=ᶠ[𝓝 x] fun _=>0 :=
      nb.mono (fun y hy=>by
        change β i y*actualFillingChartGradient (e i) u y j=0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
    exact continuousAt_const.congr E.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_chartGradient_add
#print axioms EMClassification.Tod4.actualFilling_chartGradient_smul
#print axioms EMClassification.Tod4.actualFilling_same_weightedGradient_continuous
