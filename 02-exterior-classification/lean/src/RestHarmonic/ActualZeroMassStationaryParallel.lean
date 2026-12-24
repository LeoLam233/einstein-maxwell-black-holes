import integration_tod3.RestActualZeroMassSameLeafParallel
import integration_tod3.RestActualMetricProducedFoliationNormal

/-! The original zero-mass normal is parallel not just on one
central section but on all leaves of its *same* stationary adapted
chart. The normal/lapse come from the same inverse metric, and the
true connection and vector field first jets are transported. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_stationary_written_first_jet_reads_on_central_leaf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTimeModel→E) (U : Set SpaceTimeModel) (Uo : IsOpen U) (τ : ℝ)
    (stat : ∀ y∈U,f y=f (restTimeWrittenSlice τ (restActualGraphProjection y)))
    (y : SpaceTimeModel) (hy : y∈U)
    (hb : restTimeWrittenSlice τ (restActualGraphProjection y)∈U)
    (fd : DifferentiableAt ℝ f (restTimeWrittenSlice τ (restActualGraphProjection y))) :
    fderiv ℝ f y=fderiv ℝ f (restTimeWrittenSlice τ (restActualGraphProjection y)) := by
  let P := restActualGraphProjection
  let S := restTimeWrittenSlice τ
  let z := S (P y)
  have h (w : SpaceTimeModel) (hw : w∈U) (p : P w=P y) :
      HasFDerivAt f ((fderiv ℝ f z).comp (restSpatialToSpaceTime.comp P)) w := by
    have fD : HasFDerivAt f (fderiv ℝ f z) (S (P w)) := by rw [p]; exact fd.hasFDerivAt
    have S' := rest_time_written_slice_hasFDerivAt τ (P w)
    have d := (fD.comp (P w) S').comp w P.hasFDerivAt
    have ev : f=ᶠ[𝓝 w](fun q=>f (S (P q))) := (Uo.eventually_mem hw).mono stat
    exact d.congr_of_eventuallyEq ev
  have wp : P z=P y := rest_actual_graph_projection_slice τ (P y)
  exact (h y hy rfl).fderiv.trans (h z hb wp).fderiv.symm

theorem rest_mass_actual_original_same_normal_parallel_on_stationary_translates
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ)
    (base : ∀ y∈U,restTimeWrittenSlice τ (restActualGraphProjection y)∈U)
    (stationary : ∀ y∈U,W.metric y=W.metric (restTimeWrittenSlice τ (restActualGraphProjection y)))
    (l : W.lapse=restMassTrueGraphLapse W.metric)
    (n : W.normal=restMassTrueGraphNormal W.metric)
    (P : ∀ x,restTimeWrittenSlice τ x∈U→
      W.lapse (restTimeWrittenSlice τ x)=1 ∧
      chartCovariantVectorSlot W.metric W.normal (restTimeWrittenSlice τ x)=0) :
    ∀ y∈U,W.lapse y=1 ∧ chartCovariantVectorSlot W.metric W.normal y=0 := by
  let S := restTimeWrittenSlice τ
  let B := restActualGraphProjection
  have nstat (w : SpaceTimeModel) (hw : w∈U) : W.normal w=W.normal (S (B w)) := by
    rw [n]
    unfold restMassTrueGraphNormal restMassTrueGraphLapse
    rw [stationary w hw]
  have lstat (w : SpaceTimeModel) (hw : w∈U) : W.lapse w=W.lapse (S (B w)) := by
    rw [l]
    unfold restMassTrueGraphLapse
    rw [stationary w hw]
  intro y hy
  let z := S (B y)
  have hz : z∈U := base y hy
  have N := P (B y) hz
  have jets (i j : Ix4) :
      fderiv ℝ (fun w=>W.metric w i j) y=fderiv ℝ (fun w=>W.metric w i j) z :=
    rest_mass_actual_stationary_written_first_jet_reads_on_central_leaf _ U W.O τ
      (fun w hw=>congrArg (fun F : Matrix Ix4 Ix4 ℝ=>F i j) (stationary w hw)) y hy hz
      (((W.metricC i j z hz).contDiffAt (W.O.mem_nhds hz)).differentiableAt (by simp))
  have nD : fderiv ℝ W.normal y=fderiv ℝ W.normal z :=
    rest_mass_actual_stationary_written_first_jet_reads_on_central_leaf _ U W.O τ nstat y hy hz
      (((W.normalC z hz).contDiffAt (W.O.mem_nhds hz)).differentiableAt (by simp))
  have eqΓ (a i j : Ix4) : christoffel W.metric y a i j=christoffel W.metric z a i j := by
    unfold christoffel chartPartial
    have M : W.metric y=W.metric z := stationary y hy
    rw [M]
    simp only [jets]
  have G : chartGamma W.metric y=chartGamma W.metric z := by
    unfold chartGamma
    simp only [eqΓ]
  have E : chartCovariantVectorSlot W.metric W.normal y=chartCovariantVectorSlot W.metric W.normal z := by
    unfold chartCovariantVectorSlot
    rw [nD,G,nstat y hy]
  exact ⟨(lstat y hy).trans N.1,E.trans N.2⟩

theorem RestMassActualAtlasFoliationChart.zero_mass_parallel_in_all_same_stationary_slices
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (N1 : ∀ y,N y=1) (Q0 : ∀ y,Q y=0)
    (written : MapsTo restActualGraphProjection C.U (A.chart p).target)
    (stationary : ∀ y∈C.U,C.W.metric y=C.W.metric (restTimeWrittenSlice C.τ (restActualGraphProjection y)))
    (l : C.W.lapse=restMassTrueGraphLapse C.W.metric)
    (n : C.W.normal=restMassTrueGraphNormal C.W.metric) :
    ∀ y∈C.U,C.W.lapse y=1 ∧ chartCovariantVectorSlot C.W.metric C.W.normal y=0 := by
  have h (y : SpaceTimeModel) (hy : y∈C.U) :
      C.W.lapse (restTimeWrittenSlice C.τ (restActualGraphProjection y))=1 ∧
      chartCovariantVectorSlot C.W.metric C.W.normal (restTimeWrittenSlice C.τ (restActualGraphProjection y))=0 := by
    have xT := written hy
    have P := C.original_leaf_parallel_and_vacuum_when_zero hDim (restActualGraphProjection y) xT
      N1 (Q0 _)
    have L : C.W.lapse (restTimeWrittenSlice C.τ (restActualGraphProjection y))=1 :=
      (C.nReads xT).symm.trans (N1 _)
    exact ⟨L,P.1⟩
  intro y hy
  have base : ∀ z∈C.U,restTimeWrittenSlice C.τ (restActualGraphProjection z)∈C.U :=
    fun z hz=>C.along (written hz)
  have J := rest_mass_actual_original_same_normal_parallel_on_stationary_translates C.W C.τ base
    stationary l n
  have Z : ∀ x,restTimeWrittenSlice C.τ x∈C.U→
      C.W.lapse (restTimeWrittenSlice C.τ x)=1 ∧
      chartCovariantVectorSlot C.W.metric C.W.normal (restTimeWrittenSlice C.τ x)=0 := by
    intro x hx
    have P := h (restTimeWrittenSlice C.τ x) hx
    rwa [rest_actual_graph_projection_slice] at P
  exact J Z y hy

#print axioms rest_mass_actual_stationary_written_first_jet_reads_on_central_leaf
#print axioms rest_mass_actual_original_same_normal_parallel_on_stationary_translates
#print axioms RestMassActualAtlasFoliationChart.zero_mass_parallel_in_all_same_stationary_slices
end
end EMClassification.Tod3.RestHarmonic
