import integration_tod3.RestActualFlatOriginalParallelNormal
import integration_tod3.RestActualAtlasFoliationJacobi

/-! The zero-mass alternative gives the actual zero second
fundamental form and actual Maxwell field in each true original
graph chart, and hence the genuine parallel unit normal on the
original leaf. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem RestMassActualAtlasFoliationChart.force_zero_same_K_and_F
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (x : SpaceModel) (hx : x∈(A.chart p).target)
    (e : Ix4→SpaceTimeModel)
    (en : e 0=C.W.normal (restTimeWrittenSlice C.τ x))
    (eS : ∀ i : Ix3,e i.succ 0=0)
    (ortho : ∀ i j,chartB C.W.metric (restTimeWrittenSlice C.τ x) (e i) (e j)=normDFrame i j)
    (Z : Q ((A.chart p).symm x)=0) :
    let z := restTimeWrittenSlice C.τ x
    (∀ i j : Ix3,chartB C.W.metric z (chartCovariantVectorSlot C.W.metric C.W.normal z (e i.succ))
      (e j.succ)=0) ∧ C.F z=0 := by
  let z := restTimeWrittenSlice C.τ x
  let K : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>
    chartB C.W.metric z (chartCovariantVectorSlot C.W.metric C.W.normal z (e i.succ)) (e j.succ))
  have R : Q ((A.chart p).symm x)=restMassOriginalJacobiSource C.W.metric z e K :=
    (C.qReads x hx).trans (C.W.spacetime_raychaudhuri_zero_vorticity hDim z (C.along hx) e en eS ortho)
  have P := (rest_mass_actual_Jacobi_source_nonnegative_and_zero C.W.metric C.F z e K
    (C.phys x hx) ortho (C.skew x hx)).2.mp (R.symm.trans Z)
  exact ⟨fun i j=>congrArg (fun L : Matrix Ix3 Ix3 ℝ=>L i j) P.1,P.2⟩

theorem RestMassActualAtlasFoliationChart.original_leaf_parallel_and_vacuum_when_zero
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (x : SpaceModel) (hx : x∈(A.chart p).target)
    (N1 : ∀ y,N y=1) (Q0 : Q ((A.chart p).symm x)=0) :
    let z := restTimeWrittenSlice C.τ x
    chartCovariantVectorSlot C.W.metric C.W.normal z=0 ∧ C.F z=0 := by
  let z := restTimeWrittenSlice C.τ x
  obtain ⟨e,en,eS,O⟩ := C.W.adapted z (C.along hx)
  obtain ⟨K0,F0⟩ := C.force_zero_same_K_and_F hDim x hx e en eS O Q0
  have P : C.W.spatialLapse C.τ=ᶠ[𝓝 x] (fun _=>(1:ℝ)) :=
    ((A.chart p).open_target.eventually_mem hx).mono (fun y hy=>(C.nReads hy).symm.trans (N1 _))
  exact ⟨rest_mass_original_maximal_normal_parallel_of_real_zero_K C.W C.τ x (C.along hx) e en O P K0,
    F0⟩

#print axioms RestMassActualAtlasFoliationChart.force_zero_same_K_and_F
#print axioms RestMassActualAtlasFoliationChart.original_leaf_parallel_and_vacuum_when_zero
end
end EMClassification.Tod3.RestHarmonic
