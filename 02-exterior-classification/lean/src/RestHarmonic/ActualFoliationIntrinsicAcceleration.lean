import integration_tod3.RestActualFoliationVolume
import integration_tod3.RestActualLapseMassPhysicalRicci
import integration_tod3.RestActualTrueHarmonicSlice
import integration_tod3.StationaryActualGenericChartMetric

/-! Production interface for the original maximal graph's true
adapted foliation. Every supplied field is the same physical
spacetime chart; no lapse, elliptic equation, or auxiliary
shift-flow is freely required. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

structure RestActualOriginalMaximalFoliation (U : Set SpaceTimeModel) where
  O : IsOpen U
  metric : Cov2
  normal : SpaceTimeModel→SpaceTimeModel
  lapse : SpaceTimeModel→ℝ
  metricC : ∀ i j,ContDiffOn ℝ ∞ (fun y=>metric y i j) U
  normalC : ContDiffOn ℝ ∞ normal U
  lapseC : ContDiffOn ℝ ∞ lapse U
  sym : ∀ y,(metric y).transpose=metric y
  neg : ∀ y∈U,(metric y).det<0
  lapsePos : ∀ y∈U,0<lapse y
  unit : ∀ y∈U,chartB metric y (normal y) (normal y)= -1
  lower : ∀ y∈U,∀ i : Ix4,writtenKillingOne metric normal y i=if i=0 then -lapse y else 0
  actualAllLeavesMaximal : ∀ y∈U,chartVectorDivergence metric normal y=0
  adapted : ∀ y∈U,∃ e : Ix4→SpaceTimeModel,e 0=normal y ∧
    (∀ i : Ix3,e i.succ 0=0) ∧ (∀ i j,chartB metric y (e i) (e j)=normDFrame i j)

def RestActualOriginalMaximalFoliation.spatialMetric
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ) : SpatialCov2 :=
  fun x=>restMassPhysicalSpatialBlock W.metric (restTimeWrittenSlice τ x)

def RestActualOriginalMaximalFoliation.spatialLapse
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ) : SpaceModel→ℝ :=
  W.lapse ∘ restTimeWrittenSlice τ

def RestActualOriginalMaximalFoliation.acceleration
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (z : SpaceTimeModel) : SpaceTimeModel :=
  chartCovariantVectorSlot W.metric W.normal z (W.normal z)

theorem RestActualOriginalMaximalFoliation.connection
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    (y : SpaceTimeModel) (hy : y∈U) : MetricConnectionAt W.metric y :=
  actual_genericChartMetricConnectionAt W.metric U W.O W.metricC
    (fun z a b=>congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X b a) (W.sym z))
    (fun z hz=>(W.neg z hz).ne) y hy

theorem RestActualOriginalMaximalFoliation.acceleration_and_symmetry
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    (y : SpaceTimeModel) (hy : y∈U) :
    W.acceleration y 0=0 ∧ (∀ i : Ix3,
      chartB W.metric y (W.acceleration y) (eAxis i.succ)=chartPartial W.lapse y i.succ/W.lapse y) ∧
      ∀ u v : SpaceTimeModel,u 0=0→v 0=0→
        chartB W.metric y (chartCovariantVectorSlot W.metric W.normal y u) v=
          chartB W.metric y (chartCovariantVectorSlot W.metric W.normal y v) u :=
  rest_mass_foliation_normal_acceleration_and_tangential_symmetry W.metric W.normal W.lapse y
    (W.connection y hy)
    (((W.normalC y hy).contDiffAt (W.O.mem_nhds hy)).differentiableAt (by simp))
    (W.lapsePos y hy)
    ((W.O.eventually_mem hy).mono (fun y h=>W.unit y h))
    ((W.O.eventually_mem hy).mono (fun y h=>W.lower y h))

theorem RestActualOriginalMaximalFoliation.spatial_acceleration_true_gradient
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈U)
    (hD : (W.spatialMetric τ x).det≠0) (i : Ix3) :
    W.acceleration (restTimeWrittenSlice τ x) i.succ=
      restMassNativeGradient (W.spatialMetric τ) (W.spatialLapse τ) x i/(W.spatialLapse τ x) := by
  let z := restTimeWrittenSlice τ x
  let a := W.acceleration z
  let h := W.spatialMetric τ x
  let v := fun j : Ix3=>a j.succ
  let b := fun j : Ix3=>normCutSpatialPartial (W.spatialLapse τ) x j
  let N := W.spatialLapse τ x
  obtain ⟨a0,P,_⟩ := W.acceleration_and_symmetry z hx
  have L (i : Ix3) : b i=chartPartial W.lapse z i.succ :=
    rest_actual_on_same_slice_spatial_derivative W.lapse τ x
      (((W.lapseC z hx).contDiffAt (W.O.mem_nhds hx)).differentiableAt (by simp)) i
  have Q (i : Ix3) : (h *ᵥ v) i=chartB W.metric z a (eAxis i.succ) := by
    have R : chartB W.metric z a (eAxis i.succ)=
        ∑ j : Ix4,a j*chartB W.metric z (eAxis j) (eAxis i.succ) := by
      let L := (ContinuousLinearMap.apply ℝ ℝ (eAxis i.succ)).comp (chartB W.metric z)
      have Q := congrArg L (sum_smul_eAxis a)
      simp only [map_sum,map_smul,smul_eq_mul] at Q
      exact Q.symm
    rw [R,Fin.sum_univ_succ,a0,zero_mul,zero_add]
    change (∑ j : Ix3,h i j*v j)=_
    apply Finset.sum_congr rfl
    intro j _
    rw [(W.connection z hx).symm (eAxis j.succ) (eAxis i.succ),chartB_axes]
    change W.metric z i.succ j.succ*a j.succ=a j.succ*W.metric z i.succ j.succ
    exact mul_comm _ _
  have E : h *ᵥ v=(fun j=>b j/N) := by
    funext j
    exact (Q j).trans ((P j).trans (congrArg (fun r : ℝ=>r/N) (L j).symm))
  have B : h⁻¹ *ᵥ (fun j=>b j/N)=v := by
    rw [←E,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hD),Matrix.one_mulVec]
  have R := (congrFun B i).symm
  change a i.succ=(∑ j : Ix3,h⁻¹ i j*(b j/N)) at R
  simp_rw [←mul_div_assoc,←Finset.sum_div] at R
  exact R

theorem RestActualOriginalMaximalFoliation.spacetime_raychaudhuri_zero_vorticity
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) (z : SpaceTimeModel) (hz : z∈U)
    (e : Ix4→SpaceTimeModel) (en : e 0=W.normal z)
    (er : ∀ i : Ix3,e i.succ 0=0)
    (orth : ∀ i j,chartB W.metric z (e i) (e j)=normDFrame i j) :
    let K : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>
      chartB W.metric z (chartCovariantVectorSlot W.metric W.normal z (e i.succ)) (e j.succ))
    chartVectorDivergence W.metric W.acceleration z=restMassOriginalJacobiSource W.metric z e K := by
  let K : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>
    chartB W.metric z (chartCovariantVectorSlot W.metric W.normal z (e i.succ)) (e j.succ))
  have KS (i j : Ix3) : K i j=K j i :=
    (W.acceleration_and_symmetry z hz).2.2 (e i.succ) (e j.succ) (er i) (er j)
  have near := (W.O.eventually_mem hz).mono (fun y h=>W.connection y h)
  have hn := ((W.normalC z hz).contDiffAt (W.O.mem_nhds hz)).of_le (show (1+1:WithTop ENat)≤∞ by simp)
  have hn' := (W.O.eventually_mem hz).mono
    (fun y hy=>((W.normalC y hy).contDiffAt (W.O.mem_nhds hy)).differentiableAt (by simp))
  have unit := (W.O.eventually_mem hz).mono (fun y h=>W.unit y h)
  have max : chartVectorDivergence W.metric W.normal=ᶠ[𝓝 z](fun _=>(0:ℝ)) :=
    (W.O.eventually_mem hz).mono (fun y h=>W.actualAllLeavesMaximal y h)
  have slots (i j : Ix3) : chartB W.metric z (chartCovariantVectorSlot W.metric W.normal z (e i.succ)) (e j.succ)=
      K i j+(0/2)*horizontalCurvatureMatrix 0 i j := by
    simp only [zero_div,zero_mul,add_zero]
    rfl
  have E := actualHorizontallyMaximal_raychaudhuri hDim W.metric W.normal z e en orth (W.connection z hz)
    near hn hn' unit max K 0 0 KS slots
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,zero_div,sub_zero] at E
  have R : (∑ i : Ix4,∑ j : Ix4,ricci W.metric z i j*W.normal z i*W.normal z j)=
      normActualHamiltonianRicci W.metric z e 0 0 := by
    rw [←en]
    unfold normActualHamiltonianRicci normFramePullMat
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
      change ricci W.metric z j i*e 0 j*e 0 i=e 0 j*ricci W.metric z j i*e 0 i
      ring))
  rw [R] at E
  change chartVectorDivergence W.metric W.acceleration z=restMassOriginalJacobiSource W.metric z e K
  unfold RestActualOriginalMaximalFoliation.acceleration
  simpa only [Tod3.PairedGeometry.matrixSq,Tod3.PairedGeometry.matrixDot,
    restMassOriginalJacobiSource,pow_two] using E

#print axioms RestActualOriginalMaximalFoliation.connection
#print axioms RestActualOriginalMaximalFoliation.spatial_acceleration_true_gradient
#print axioms RestActualOriginalMaximalFoliation.spacetime_raychaudhuri_zero_vorticity
end
end EMClassification.Tod3.RestHarmonic
