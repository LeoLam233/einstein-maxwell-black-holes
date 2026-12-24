import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_ROUGH_LP_R6
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_READ_R7

/-! The same completed weighted gradient really gives an
ordinary local L² derivative after dividing by its own nonzero
partition factor on the smaller actual chart. The lower bound
is fixed on that chart, independent of all loads and solutions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [Fintype ι]

theorem actualFilling_native_divided_physical_gradient_locally_L2
    (A : ActualSpatialMetricAtlas B)
    (p : B) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty)
    (Ks : K⊆(A.chart p).source)
    (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart p) '' K)
    (b : SpaceModel→ℝ) (bC : ContinuousOn b O) (δ : ℝ) (δ₀ : 0<δ)
    (lower : ∀ y∈O,δ≤|b y|)
    (W : Lp (ActualFillingGradientSlots ι) 2 A.volume) (k : ι) (i : Ix3) :
    MemLp (fun y=>W ((A.chart p).symm y) (k,i)/b y) 2 ((volume : Measure SpaceModel).restrict O) ∧
    LocallyIntegrableOn (fun y=>W ((A.chart p).symm y) (k,i)/b y) O volume := by
  classical
  let ν := (volume : Measure SpaceModel).restrict O
  let e := A.chart p
  let f := fun y=>W (e.symm y) (k,i)
  let g := (O:Set SpaceModel).piecewise (fun y=>(b y)⁻¹) (fun _=>0)
  have fW : MemLp ((W:B→ActualFillingGradientSlots ι) ∘ e.symm) 2 ν :=
    (actualFilling_physical_compact_chart_memLp A p K Kc Kn Ks
      (W:B→ActualFillingGradientSlots ι) 2 (Lp.memLp W)).mono_measure (Measure.restrict_mono Ot le_rfl)
  let L₀ : ActualFillingGradientSlots ι→L[ℝ]ℝ := EuclideanSpace.proj (k,i)
  have fP : MemLp f 2 ν := L₀.comp_memLp' fW
  have H (y : SpaceModel) (hy : y∈O) : b y≠0 := abs_pos.mp (δ₀.trans_le (lower y hy))
  have gC : ContinuousOn (fun y=>(b y)⁻¹) O := fun y hy=>(bC y hy).inv₀ (H y hy)
  have gM : Measurable g :=
    gC.measurable_piecewise continuous_const.continuousOn O.isOpen.measurableSet
  have G0 (y : SpaceModel) (hy : y∈O) : g y=(b y)⁻¹ := piecewise_eq_of_mem _ _ _ hy
  have G : MemLp (fun y=>f y*g y) 2 ν := by
    apply (fP.abs.const_mul δ⁻¹).mono' (fP.aestronglyMeasurable.mul gM.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
    change ‖f y*g y‖≤δ⁻¹*|f y|
    rw [G0 y hy,Real.norm_eq_abs,←div_eq_mul_inv,abs_div,mul_comm δ⁻¹,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (abs_nonneg _) δ₀ (lower y hy)
  have P : MemLp (fun y=>f y/b y) 2 ν := by
    refine G.ae_eq ?_
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
    change f y*g y=f y/b y
    rw [G0 y hy,div_eq_mul_inv]
  have T : IsCompact (e '' K) := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  let _ : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure SpaceModel).restrict O) Set.univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ot).trans_lt T.measure_lt_top⟩
  have I : IntegrableOn (fun y=>f y/b y) O volume := P.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  exact ⟨P,I.locallyIntegrableOn⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_divided_physical_gradient_locally_L2
