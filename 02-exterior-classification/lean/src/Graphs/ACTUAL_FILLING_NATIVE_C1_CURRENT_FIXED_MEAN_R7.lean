import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_PHYSICAL_CUTOFF_R2
import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2
import TOD4_GRAPH_ACTUAL_FILLING_WRITE_COMPACT_PHYSICAL_CORE

/-! The nonlinear graph residual has exactly zero average on
the fixed volume of the compact double, for its true C¹ current.
The original actual partition localizes the same physical
equation; it does not project the residual onto a new target. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]

theorem ActualFillingC1PhysicalCurrent.compact_cutoff_same_physical_mean
    {A : ActualSpatialMetricAtlas B} [IsFiniteMeasure A.volume]
    (J : ActualFillingC1PhysicalCurrent A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (p : B) (χ : B→ℝ) (χC : ContMDiff CutModel 𝓘(ℝ) ∞ χ)
    (K : HasCompactSupport χ) (S : tsupport χ⊆(A.chart p).source) :
    Integrable (J.cutoff he χ χC).samePhysicalDiv A.volume ∧
      (∫ x,(J.cutoff he χ χC).samePhysicalDiv x ∂A.volume)=0 := by
  classical
  let e := A.chart p
  let O : Opens SpaceModel := ⟨e.target,e.open_target⟩
  let q := actualFillingWriteCompactChart e χ
  let Q := J.cutoff he χ χC
  let ρ := actualHorizontalChartDensity (A.metric p)
  let U := fun i y=>ρ y*J.field p y i
  let D := actualFillingWrittenDiv (fun i=>q*U i)
  let V := actualFillingPhysicalChartTest A p D
  have qR := actualFilling_written_compact_chart_same_smooth e (he p) χ χC K S
  have QT : SmoothLocalTest O q := ⟨qR.1,qR.2.1,by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := qR.2.2.1 hy
    exact e.map_source (S hx)⟩
  have U1 (i : Ix3) : ContDiffOn ℝ 1 (U i) O := by
    have RC : ContDiffOn ℝ ∞ ρ O :=
      (actualMatrix_det_contDiffOn e.target (A.metric p) (A.metricSmooth p)).sqrt
        (fun y hy=>(A.metricPositive p y hy).ne')
    exact (RC.of_le (by simp)).mul (J.diff p i)
  have vEq (x : B) : Q.samePhysicalDiv x=V x := by
    by_cases hx : x∈e.source
    · have hy := e.map_source hx
      have De : D (e x)=
          actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric p) (Q.field p)) (e x) := by
        unfold D actualFillingWrittenDiv actualSpatialCoordinateDivergence
        apply Finset.sum_congr rfl
        intro i _
        have E : (q*U i)=ᶠ[𝓝 (e x)] (fun y=>ρ y*Q.field p y i) := by
          filter_upwards [qR.2.2.2 _ hy] with y H
          change q y*(ρ y*J.field p y i)=ρ y*(χ (e.symm y)*J.field p y i)
          change q y=χ (e.symm y) at H
          rw [H]
          ring
        exact congrArg (fun f : SpaceModel→L[ℝ]ℝ=>f (endUnitAxis i)) E.fderiv_eq
      have k : V x=D (e x)/ρ (e x) := piecewise_eq_of_mem _ _ _ hx
      rw [k,De]
      exact Q.same_written_div_on_overlap x p x ⟨A.memSource x,hx⟩
    · let f := A.chart x
      have hv := f.map_source (A.memSource x)
      have tg := (f.continuousOn_symm.continuousAt (f.open_target.mem_nhds hv)).tendsto
      have ty : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
        rwa [f.left_inv (A.memSource x)] at tg
      have sχ : x∉tsupport χ := fun k=>hx (S k)
      have χ0 : χ=ᶠ[𝓝 x] fun _=>0 :=
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem sχ).mono
          (fun y hy=>image_eq_zero_of_notMem_tsupport hy)
      have χw : (χ∘f.symm)=ᶠ[𝓝 (f x)] fun _=>0 := χ0.comp_tendsto ty
      have zero (i : Ix3) : chartDirectional (endUnitAxis i) (χ∘f.symm) (f x)=0 := by
        unfold chartDirectional
        rw [χw.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) (f x)).fderiv,_root_.zero_apply]
      change Q.writtenDiv x (f x)=V x
      rw [J.cutoff_same_written_product he χ χC x (f x) hv,
        f.left_inv (A.memSource x),image_eq_zero_of_notMem_tsupport sχ]
      rw [zero_mul,zero_add]
      change (∑ i : Ix3,chartDirectional (endUnitAxis i) (χ∘f.symm) (f x)*J.field x (f x) i)=V x
      calc
        _ = 0 := Finset.sum_eq_zero (fun i _=>by rw [zero i,zero_mul])
        _ = V x := by
          unfold V actualFillingPhysicalChartTest
          rw [piecewise_eq_of_notMem _ _ _ hx]
  rw [show Q.samePhysicalDiv=V from funext vEq]
  exact actualFilling_true_C1_compact_divergence_in_original_volume A p O Subset.rfl q U QT U1

variable [T2Space B] [IsManifold CutModel ∞ B] [CompactSpace B]

set_option maxHeartbeats 1600000 in
theorem actualFilling_physical_C1_current_same_fixed_mean_zero
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (J : ActualFillingC1PhysicalCurrent A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target) :
    Integrable J.samePhysicalDiv A.volume ∧ (∫ x,J.samePhysicalDiv x ∂A.volume)=0 := by
  classical
  obtain ⟨χ,P,H,S⟩ := actualGraph_closed_filling_finite_smooth_partition (fun p=>(A.chart p).source)
    (fun p=>(A.chart p).open_source) A.memSource
  let C := fun p x=>
    if h : p∈P then (J.cutoff he (χ p) (H p h).1).samePhysicalDiv x else 0
  have eq : (fun x=>∑ p∈P,C p x)=J.samePhysicalDiv := by
    funext x
    let e := A.chart x
    let y := e x
    let g := fun p=>χ p∘e.symm
    have yy : y∈e.target := e.map_source (A.memSource x)
    have gd (p : B) (hp : p∈P) : DifferentiableAt ℝ (g p) y :=
      ((actualFilling_written_scalar_smooth_on_same_chart e (he x) (χ p) (H p hp).1).contDiffAt
        (e.open_target.mem_nhds yy)).differentiableAt (by simp)
    have say : (fun y=>∑ p∈P,g p y)=fun _=>1 := funext (fun a=>S (e.symm a))
    have diff (i : Ix3) : (∑ p∈P,chartDirectional (endUnitAxis i) (g p) y)=0 := by
      have d := congrArg (fun f : SpaceModel→ℝ=>fderiv ℝ f y) say
      rw [fderiv_fun_sum gd,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).fderiv] at d
      exact (map_sum (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i))
        (fun p=>fderiv ℝ (g p) y) P).symm.trans
          (congrArg (fun f : SpaceModel→L[ℝ]ℝ=>f (endUnitAxis i)) d)
    have E (p : B) (hp : p∈P) :
        C p x=χ p x*J.samePhysicalDiv x+
          ∑ i : Ix3,chartDirectional (endUnitAxis i) (g p) y*J.field x y i := by
      unfold C
      rw [dite_eq_left hp]
      change (J.cutoff he (χ p) (H p hp).1).writtenDiv x y=_
      rw [J.cutoff_same_written_product he (χ p) (H p hp).1 x y yy,e.left_inv (A.memSource x)]
      rfl
    rw [Finset.sum_congr rfl E,Finset.sum_add_distrib,←Finset.sum_mul,S,one_mul,
      Finset.sum_comm]
    simp_rw [←Finset.sum_mul,diff,zero_mul,Finset.sum_const_zero,add_zero]
  have I (p : B) (hp : p∈P) : Integrable (C p) A.volume ∧ (∫ x,C p x ∂A.volume)=0 := by
    have r := J.compact_cutoff_same_physical_mean he p (χ p) (H p hp).1 (H p hp).2.1 (H p hp).2.2.1
    simpa only [C,dite_eq_left hp] using r
  rw [←eq]
  refine ⟨integrable_finsetSum _ (fun p hp=>(I p hp).1),?_⟩
  rw [integral_finsetSum _ (fun p hp=>(I p hp).1)]
  exact Finset.sum_eq_zero (fun p hp=>(I p hp).2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC1PhysicalCurrent.compact_cutoff_same_physical_mean
#print axioms EMClassification.Tod4.actualFilling_physical_C1_current_same_fixed_mean_zero