import integration_tod3.SpinActualWrittenVolumeTransfer
import integration_tod3.SpinActualRestrictedPhysicalLift
import integration_tod3.SpinActualPhysicalReflectionVolume

/-! Restricting the actual spin atlas to an open half or connected
core does not change its measure. The chart metrics are literally
the original written metrics; the inclusion preserves the same
three-dimensional physical volume restricted to that exact set. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

namespace ActualSpatialMetricAtlas

theorem actual_open_subatlas_chart_measures_same_original_piece
    (A : ActualSpatialMetricAtlas M) (W : Set M) (Wo : IsOpen W) [Nonempty W]
    (p : W) {S : Set W} (Sm : MeasurableSet S)
    (sub : S⊆((A.restrictOpen W Wo).chart p).source) :
    (A.restrictOpen W Wo).volume S=A.volume (Subtype.val '' S) := by
  let B := A.restrictOpen W Wo
  let v : W→M := Subtype.val
  have vm : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe Wo.measurableSet
  have im : MeasurableSet (v '' S) := vm.measurableSet_image.mpr Sm
  have si : v '' S⊆(A.chart p.val).source := by
    rintro _ ⟨x,xs,rfl⟩
    exact A.restrictOpenChart_mem_ambient W Wo p x (sub xs)
  rw [B.actual_spatial_volume_read_in_writing p Sm sub,
    A.actual_spatial_volume_read_in_writing p.val im si]
  change (B.writtenVolume p) (B.chart p '' S)=
    (A.writtenVolume p.val) (A.chart p.val '' (v '' S))
  have img : B.chart p '' S=A.chart p.val '' (v '' S) := by
    rw [image_image]
    exact image_congr (fun x _=>A.restrictOpenChart_apply W Wo p x)
  rw [img]
  rfl

theorem actual_open_subatlas_volume_is_restriction_of_same_physical_volume
    (A : ActualSpatialMetricAtlas M) (W : Set M) (Wo : IsOpen W) [Nonempty W] :
    MeasurePreserving (Subtype.val : W→M) (A.restrictOpen W Wo).volume (A.volume.restrict W) := by
  let B := A.restrictOpen W Wo
  let v : W→M := Subtype.val
  let V := fun p : W=>(B.chart p).source
  have o (p : W) : IsOpen (V p) := (B.chart p).open_source
  have C : univ⊆⋃ p,V p := fun x _=>mem_iUnion.mpr ⟨x,B.memSource x⟩
  obtain ⟨f,fc⟩ := isLindelof_univ.indexed_countable_subcover V o C
  have vm : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe Wo.measurableSet
  have E {S : Set W} (Sm : MeasurableSet S) : B.volume S=A.volume (v '' S) := by
    obtain ⟨P,Pm,sub,disj,union⟩ := rayFlux_disjoint_borel_pieces S (V ∘ f) Sm
      (fun n=>(o (f n)).measurableSet) (fun x _=>fc (mem_univ x))
    have G (n : ℕ) : B.volume (P n)=A.volume (v '' P n) :=
      A.actual_open_subatlas_chart_measures_same_original_piece W Wo (f n) (Pm n) (sub n)
    have disj' : Pairwise (Disjoint on fun n=>v '' P n) := by
      intro i j ij
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,X,rfl⟩ ⟨y,Y,e⟩
      have eq : y=x := vm.injective e
      exact Set.disjoint_left.mp (disj ij) X (eq ▸ Y)
    have pm (n : ℕ) : MeasurableSet (v '' P n) := vm.measurableSet_image.mpr (Pm n)
    calc
      _=B.volume (⋃ n,P n) := by rw [union]
      _=∑' n,B.volume (P n) := measure_iUnion disj Pm
      _=∑' n,A.volume (v '' P n) := tsum_congr G
      _=A.volume (v '' S) := by rw [←measure_iUnion disj' pm,←image_iUnion,union]
  refine ⟨vm.measurable,?_⟩
  ext S Sm
  change Measure.map v B.volume S=(A.volume.restrict W) S
  rw [Measure.map_apply vm.measurable Sm,E (vm.measurable Sm),Measure.restrict_apply Sm,
    Set.image_preimage_eq_inter_range,Subtype.range_coe]

#print axioms actual_open_subatlas_chart_measures_same_original_piece
#print axioms actual_open_subatlas_volume_is_restriction_of_same_physical_volume
end ActualSpatialMetricAtlas
end
end EMClassification.Tod3.SpinClifford
