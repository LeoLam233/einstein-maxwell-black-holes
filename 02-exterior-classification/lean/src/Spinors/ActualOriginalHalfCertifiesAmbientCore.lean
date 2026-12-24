import integration_tod3.SpinActualOriginalAnnulusCoreWindows
import integration_tod3.SpinActualRestrictedPhysicalLift

/-! Build each finite compactly controlled core inside the *original*
open half, even if the ambient atlas lives on a reflected manifold.
The compact cubes project from the actual restricted atlas without
moving their coordinates, charts, or the fixed physical annulus. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter Function Tod4 SpinClifford SpinEnd Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]

structure ActualOriginalSideFiniteCore (A : ActualSpatialMetricAtlas M) (W : Set M) where
  core : Set M
  coreOpen : IsOpen core
  coreConnected : IsPreconnected core
  coreClosureCompact : IsCompact (closure core)
  staysOriginal : closure core⊆W
  I : Type u
  finite : Fintype I
  center : I→core
  a : I→ℝ
  b : I→ℝ
  c : I→ℝ
  L : I→ℝ
  width : ∀ i,0<L i
  closedInAmbient : ∀ i,actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i)⊆
    (A.chart (center i).val).target
  closedInOriginal : ∀ i,A.physicalImage (center i).val
    (actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (L i))⊆W
  openInCore : ∀ i,A.physicalImage (center i).val
    (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i))⊆core
  coversCore : ∀ x∈core,∃ i,x∈A.physicalImage (center i).val
    (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (L i))

omit [T2Space M] in
theorem actual_compact_subset_lifts_to_one_open_half (W C : Set M) (Wo : IsOpen W) (K : IsCompact C) (CW : C⊆W) :
    IsCompact ((Subtype.val : W→M) ⁻¹' C) := by
  have I : Topology.IsEmbedding (Subtype.val : W→M) := Wo.isOpenEmbedding_subtypeVal.isEmbedding
  apply I.isCompact_iff.mpr
  convert K using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    exact ⟨⟨y,CW hy⟩,hy,rfl⟩

theorem actual_original_side_core_contains_same_fixed_compact_annulus
    (A : ActualSpatialMetricAtlas M) (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W)
    (z : M) (hz : z∈W) (J C : Set M) (Jc : IsCompact J) (Cc : IsCompact C)
    (JW : J⊆W) (CW : C⊆W) :
    ∃ G : ActualOriginalSideFiniteCore A W,z∈G.core ∧ J∪C⊆G.core := by
  classical
  let z' : W := ⟨z,hz⟩
  let _ : Nonempty W := ⟨z'⟩
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp Wp
  let B := A.restrictOpen W Wo
  let J' : Set W := Subtype.val ⁻¹' J
  let C' : Set W := Subtype.val ⁻¹' C
  obtain ⟨D,Dz,Dcover⟩ := actual_open_physical_core_windows_from_true_connected_atlas B z' J' C'
    (actual_compact_subset_lifts_to_one_open_half W J Wo Jc JW)
    (actual_compact_subset_lifts_to_one_open_half W C Wo Cc CW)
  let I := {x : W // x∈D.centers}
  let V := (Subtype.val : W→M) '' D.core
  let p (i : I) : V := ⟨i.val.val,⟨i.val,D.centerIn i,rfl⟩⟩
  have Vo : IsOpen V := Wo.isOpenEmbedding_subtypeVal.isOpenMap _ D.coreOpen
  have Vp : IsPreconnected V := D.coreConnected.image Subtype.val continuous_subtype_val.continuousOn
  have cK : IsCompact ((Subtype.val : W→M) '' closure D.core) := D.coreClosureCompact.image continuous_subtype_val
  have K : closure V⊆(Subtype.val : W→M) '' closure D.core :=
    closure_minimal (image_mono subset_closure) cK.isClosed
  let Lc (i : I) := actualSpaceCubeCL.symm '' actualClosedCube (D.a i) (D.b i) (D.c i) (D.L i)
  let Lo (i : I) := actualSpaceCubeCL ⁻¹' actualOpenCube (D.a i) (D.b i) (D.c i) (D.L i)
  have ldc (i : I) : Lc i⊆(B.chart i.val).target := D.closedInAmbient i
  have clo (i : I) : Lo i⊆Lc i := by
    intro y hy
    refine ⟨actualSpaceCubeCL y,?_,actualSpaceCubeCL.symm_apply_apply y⟩
    exact ⟨⟨⟨hy.1.1.1.le,hy.1.1.2.le⟩,⟨hy.1.2.1.le,hy.1.2.2.le⟩⟩,⟨hy.2.1.le,hy.2.2.le⟩⟩
  have src (i : I) (y : SpaceModel) (hy : y∈Lc i) :
      y∈(A.chart (p i).val).target ∧ (A.chart (p i).val).symm y∈W := by
    have T := ldc i hy
    change y∈(A.restrictOpenChart W Wo i.val).target at T
    rw [A.restrictOpenChart_target W Wo] at T
    exact T
  have read (i : I) (y : SpaceModel) (hy : y∈Lo i) :
      ((B.chart i.val).symm y).val=(A.chart (p i).val).symm y :=
    A.restrictOpenChart_inv_apply W Wo i.val y (ldc i (clo i hy))
  refine ⟨{
    core := V
    coreOpen := Vo
    coreConnected := Vp
    coreClosureCompact := cK.of_isClosed_subset isClosed_closure K
    staysOriginal := fun x hx=>by
      obtain ⟨q,_,rfl⟩ := K hx
      exact q.property
    I := I
    finite := inferInstance
    center := p
    a := D.a
    b := D.b
    c := D.c
    L := D.L
    width := D.width
    closedInAmbient := fun i y hy=>(src i y hy).1
    closedInOriginal := ?_
    openInCore := ?_
    coversCore := ?_ },⟨z',Dz,rfl⟩,?_⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact (src i y hy).2
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨(B.chart i.val).symm y,D.openInCore i ⟨y,hy,rfl⟩,read i y hy⟩
  · intro x hx
    obtain ⟨x',hx',rfl⟩ := hx
    obtain ⟨i,y,hy,ey⟩ := D.coversCore x' hx'
    exact ⟨i,y,hy,(read i y hy).symm.trans (congrArg Subtype.val ey)⟩
  · intro x hx
    have xW : x∈W := hx.elim (fun h=>JW h) (fun h=>CW h)
    let x' : W := ⟨x,xW⟩
    exact ⟨x',Dcover (show x'∈J'∪C' from hx),rfl⟩

theorem actual_original_side_windows_cover_each_point_and_same_registered_shell
    (A : ActualSpatialMetricAtlas M) (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W)
    (x p : M) (hx : x∈W) (s : ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s≤‖y‖→y∈(A.chart p).target)
    (haveShell : actualRegisteredClosedLogAnnulus A p s⊆W) :
    ∃ G : ActualOriginalSideFiniteCore A W,x∈G.core ∧ actualRegisteredClosedLogAnnulus A p s⊆G.core := by
  obtain ⟨G,g,sub⟩ := actual_original_side_core_contains_same_fixed_compact_annulus A W Wo Wp x hx
    {x} (actualRegisteredClosedLogAnnulus A p s) isCompact_singleton
    (actual_registered_closed_log_annulus_compact A p s tail) (singleton_subset_iff.mpr hx) haveShell
  exact ⟨G,g,subset_union_right.trans sub⟩

#print axioms actual_compact_subset_lifts_to_one_open_half
#print axioms actual_original_side_core_contains_same_fixed_compact_annulus
#print axioms actual_original_side_windows_cover_each_point_and_same_registered_shell
end
end EMClassification.Tod3.SpinCompactness