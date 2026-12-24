import integration_tod3.SpinActualConnectedFinitePhysicalCubes
import integration_tod3.SpinActualOpenAndFullPhysicalCubes
import integration_tod3.SpinActualRegisteredGrowingRadialDerivative
import integration_tod3.SpinActualWrittenVolumeTransfer

/-! The genuine fixed original-end annulus and any desired compact
observation produce an actual connected finite physical core.
Only its primitive windows need lie in the open core; their
closed cubes retain their original ambient chart. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinEnd Metric
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M : Type*} [TopologicalSpace M]

def actualRegisteredClosedLogAnnulus (A : ActualSpatialMetricAtlas M) (p : M) (s : ℝ) : Set M :=
  actualMarkedPolarRayMap A p '' ((univ : Set GraphUnitSphere)×ˢ Icc s (s+1))

theorem actual_registered_closed_log_annulus_compact
    (A : ActualSpatialMetricAtlas M) (p : M) (s : ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s≤‖y‖→y∈(A.chart p).target) :
    IsCompact (actualRegisteredClosedLogAnnulus A p s) := by
  let e := A.chart p
  let K := (univ : Set GraphUnitSphere)×ˢ Icc s (s+1)
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  have KC : IsCompact K := isCompact_univ.prod isCompact_Icc
  have into : MapsTo actualSpinPolarLog K e.target := by
    intro z hz
    apply tail
    rw [actual_spinPolarLog_radius]
    exact Real.exp_le_exp.mpr hz.2.1
  have c : ContinuousOn (actualMarkedPolarRayMap A p) K :=
    (e.symm.continuousOn.comp actual_spinPolarLog_continuous.continuousOn into).congr (fun z hz=>by
      classical
      unfold actualMarkedPolarRayMap nullAreaChartExtension
      exact piecewise_eq_of_mem _ _ _ (into hz))
  exact KC.image_of_continuousOn c

theorem actual_registered_log_shell_reads_inside_its_closed_annulus
    (A : ActualSpatialMetricAtlas M) (p : M) (s : ℝ) (a : GraphUnitSphere) (t : ℝ)
    (ht : t∈Ioc s (s+1)) :
    actualMarkedPolarRayMap A p (a,t)∈actualRegisteredClosedLogAnnulus A p s :=
  ⟨(a,t),⟨mem_univ _,⟨ht.1.le,ht.2⟩⟩,rfl⟩

structure ActualOpenCoreAmbientWindows (A : ActualSpatialMetricAtlas M) where
  core : Set M
  coreOpen : IsOpen core
  coreConnected : IsPreconnected core
  coreClosureCompact : IsCompact (closure core)
  centers : Finset M
  centerIn : ∀ i : {x : M // x∈centers},i.val∈core
  a : {x : M // x∈centers}→ℝ
  b : {x : M // x∈centers}→ℝ
  c : {x : M // x∈centers}→ℝ
  L : {x : M // x∈centers}→ℝ
  width : ∀ i,0<L i
  closedInAmbient : ∀ i,actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i)⊆(A.chart i.val).target
  openInCore : ∀ i,A.physicalImage i.val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i))⊆core
  coversCore : ∀ x∈core,∃ i,x∈A.physicalImage i.val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i))

def ActualOpenCoreAmbientWindows.coreCenter {A : ActualSpatialMetricAtlas M}
    (C : ActualOpenCoreAmbientWindows A) (i : {x : M // x∈C.centers}) : C.core :=
  ⟨i.val,C.centerIn i⟩

theorem actual_openCore_ball_faces_are_not_required_by_measure (a b c L : ℝ) :
    cubeLebesgue.restrict (actualOpenCube a b c L)=cubeLebesgue.restrict (cubeCell a b c L) :=
  actual_open_cartesian_cube_same_full_cell_volume a b c L

variable [T2Space M] [PreconnectedSpace M]

theorem actual_open_physical_core_windows_from_true_connected_atlas
    (A : ActualSpatialMetricAtlas M) (z : M) (J C : Set M) (Jc : IsCompact J) (Cc : IsCompact C) :
    ∃ U : ActualOpenCoreAmbientWindows A,z∈U.core ∧ J∪C⊆U.core := by
  classical
  obtain ⟨δ,N,bz,hJK,o,pre,data⟩ :=
    actual_finite_connected_cartesian_cubes_contain_true_compact_and_annulus A z J C Jc Cc
  let I := {p : M // p∈N}
  let center (p : M) := actualSpaceCubeCL (A.chart p p)
  let V (p : M) := (A.chart p).symm '' (actualSpaceCubeCL ⁻¹' Metric.ball (center p) (δ p))
  let K (p : M) := (A.chart p).symm '' (actualSpaceCubeCL ⁻¹' Metric.closedBall (center p) (δ p))
  let W := actualFinitePhysicalPatchUnion V N
  let a (i : I) := (center i.val).1.1-δ i.val
  let b (i : I) := (center i.val).1.2-δ i.val
  let c (i : I) := (center i.val).2-δ i.val
  let L (i : I) := 2*δ i.val
  have Vread (i : I) : V i.val=A.physicalImage i.val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i)) := by
    change (A.chart i.val).symm '' _=(A.chart i.val).symm '' _
    rw [actual_open_chart_ball_is_cartesian_cube]
  have cover (x : M) (hx : x∈W) : ∃ i : I,x∈V i.val := by
    obtain ⟨p,h⟩ := mem_iUnion.mp hx
    obtain ⟨np,hp⟩ := mem_iUnion.mp h
    exact ⟨⟨p,np⟩,hp⟩
  have vW (i : I) : V i.val⊆W := fun x hx=>mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨i.property,hx⟩⟩
  have kc : IsCompact (⋃ i : I,K i.val) := isCompact_iUnion fun i=>(data i.val i.property).2.2.1
  have cl : IsCompact (closure W) := by
    apply kc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ kc.isClosed
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact mem_iUnion.mpr ⟨i,(data i.val i.property).2.2.2.1 (subset_closure hi)⟩
  refine ⟨{
    core := W
    coreOpen := o
    coreConnected := pre
    coreClosureCompact := cl
    centers := N
    centerIn := fun i=>vW i (data i.val i.property).2.1
    a := a
    b := b
    c := c
    L := L
    width := fun i=>mul_pos (by norm_num) (data i.val i.property).1
    closedInAmbient := ?_
    openInCore := fun i=>Vread i ▸ vW i
    coversCore := ?_ },bz,hJK⟩
  · intro i
    have C' : actualClosedCube (a i) (b i) (c i) (L i)=Metric.closedBall (center i.val) (δ i.val) :=
      (actual_closed_chart_ball_is_cartesian_cube _ _).symm
    rw [C']
    rintro x ⟨q,qc,rfl⟩
    apply (data i.val i.property).2.2.2.2.2
    change actualSpaceCubeCL (actualSpaceCubeCL.symm q)∈Metric.closedBall (center i.val) (δ i.val)
    rwa [actualSpaceCubeCL.apply_symm_apply]
  · intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨i,Vread i ▸ hi⟩

#print axioms actual_registered_closed_log_annulus_compact
#print axioms actual_open_physical_core_windows_from_true_connected_atlas
end
end EMClassification.Tod3.SpinCompactness
