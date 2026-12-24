import C30RSeatEndsReferenceAnnuli
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Compactness of the actual zero-clock level and covariance of the
same spacetime tube supply, for all real stationary times, its original
positive DOC and its exact factorization: only the ZERO-time reference
map is a potential local diffeomorphism. Nothing in this argument
imposes injectivity or bounded derivative on the real S1 recut height. -/
theorem the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference
    {C:Type*}[TopologicalSpace C][CompactSpace C](H:ClassificationInput (M:=M) (S:=S))
    (P:StationaryFlow C)(s:ℝ→ℝ)(J:ℝ→ℝ×C→M)(δ:ℝ)(dp:0<δ)
    (enter:∀y:C,∀ᶠ a:ℝ×C in 𝓝 (0,y),0<a.1→J a.1 (0,a.2)∈H.outside)
    (isometry:∀r∈Ioo (0:ℝ) δ,∀t w,J r (w.1+t,P.eval t w.2)=H.flow.eval (s t) (J r w)):
    ∃ε>0,ε≤δ ∧ ∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
      (∀r w,(j r w).val=J r.val w) ∧
      (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval (s t) (j r w).val) ∧
      let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
      ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2):=by
  let D:Set (ℝ×C):={z|0<z.1→J z.1 (0,z.2)∈H.outside}
  have all:({(0:ℝ)}:Set ℝ)×ˢ (univ:Set C)⊆interior D:=by
    rintro ⟨r,y⟩ ⟨v,_⟩;obtain rfl:r=0:=v
    exact mem_interior_iff_mem_nhds.mpr (enter y)
  obtain ⟨U,V,uo,_,uz,vc,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior all
  obtain ⟨a,ap,small⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (uz (mem_singleton (0:ℝ))))
  let ε:=min a δ
  have εp:0<ε:=lt_min ap dp
  have zero(r:↥(Ioo (0:ℝ) ε))(y:C):J r.val (0,y)∈H.outside:=by
    have rad:(r:ℝ)∈U:=small (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos r.property.1];exact r.property.2.trans_le (min_le_left _ _))
    have d:(r.val,y)∈D:=interior_subset (inc ⟨rad,vc (mem_univ _)⟩)
    exact d r.property.1
  have back(t:ℝ)(y:C):((0:ℝ)+t,P.eval t (P.eval (-t) y))=(t,y):=by
    apply Prod.ext (zero_add _)
    change P.eval t (P.eval (-t) y)=y
    rw [←P.add,add_neg_cancel,P.zero]
  have state(r:↥(Ioo (0:ℝ) ε))(w:ℝ×C):J r.val w=H.flow.eval (s w.1) (J r.val (0,P.eval (-w.1) w.2)):=by
    have v:=isometry r.val ⟨r.property.1,r.property.2.trans_le (min_le_right _ _)⟩ w.1 (0,P.eval (-w.1) w.2)
    rwa [back] at v
  let j:=fun (r:↥(Ioo (0:ℝ) ε))(w:ℝ×C)=>(⟨J r.val w,(state r w).symm ▸ H.outside_stationary (s w.1) (zero r _)⟩:H.actualOutsideOpen)
  refine ⟨ε,εp,min_le_right _ _,j,fun _ _=>rfl,fun r t w=>isometry r.val ⟨r.property.1,r.property.2.trans_le (min_le_right _ _)⟩ t w,?_⟩
  intro b h z
  symm
  apply Quotient.sound
  exact ⟨s (h z),(state z.1 (h z,z.2)).symm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference
