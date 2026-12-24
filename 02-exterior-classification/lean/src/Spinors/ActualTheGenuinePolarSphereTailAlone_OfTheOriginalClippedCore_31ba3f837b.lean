import integration_tod3.SpinActualEachTrueAngularStarTimesTheWholeOpenRadialTailIsASimplyConnectedAnnularWindow
import integration_tod3.SpinActualTheTrueMarkedSphereProvidesAllEdgeCellsAndTheirBoundaryFaceReadingsAtOnePhysicalHeight

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
variable {J X B C F E:Type*} [Fintype J] [DecidableEq J] [Fintype F] [Fintype E]
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]

theorem actual_spin_the_spherical_end_gives_zero_native_boundary_charge_from_its_true_angular_marking_at_a_single_height
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀y,r (inc y)=y)
    (H:(ContinuousMap.id X).Homotopy (inc.comp r)) (fixed:∀t x,r (H (t,x))=r x)
    (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K) {A:ActualSpatialMetricAtlas X}
    (P:ActualC30RMarkedSpinPrelift A) (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (owner:J→X) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K e {j})
    (lab:X→J) (chart:∀p,(A.chart p).source=r ⁻¹' actualSpinPhysicalOpenStar K e {lab p})
    (V:TopologicalSpace.Opens X) (b:ℝ) (D:V≃ₜB×Ioi b)
    (L:Set (Finset J)) (ang:B≃ₜactualSpinBarycentricUnderlying L) (clip:∀v:V,(e (r v.val)).val=(ang (D v).1).val)
    (g:OpenPartialHomeomorph X SpaceModel) (src:g.source=(V:Set X))
    (fwd:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward g (A.chart p)) (actualSpinAnnularChartOverlap g (A.chart p)))
    (back:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) g) (actualSpinAnnularChartOverlap (A.chart p) g))
    (tri:F→Fin 3→J) (edge:F→Fin 3→E) (pair:E→Fin 2→J)
    (ordered:∀f i,pair (edge f i)=actualSpinOrientedTriangleEdges (tri f) i)
    (flags:(F×Fin 3)≃(E×Fin 2)) (flagged:∀x,(flags x).1=edge x.1 x.2)
    (fb:∀f,∃s∈K,Finset.univ.image (tri f)⊆s) (boundary:∀f,∃s∈L,Finset.univ.image (tri f)⊆s):
    let y:=fun f=>inc (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (Finset.univ.image (tri f)) (Finset.univ_nonempty.image _) (fb f)))
    (∑f,P.defect (owner (tri f 0)) (owner (tri f 1)) (owner (tri f 2)) (y f))=0 := by
  classical
  intro y
  let ht:Ioi b:=⟨b+1,by simp⟩
  let k:ContinuousMap B X:=⟨fun w=>(D.symm (w,ht)).val,continuous_subtype_val.comp (D.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have marked (p:X) (v:V):v.val∈(A.chart p).source ↔ (D v).1∈actualSpinPhysicalOpenStar L ang {lab p}:=by
    rw [chart]
    change (∀j∈({lab p}:Finset J),0<(e (r v.val)).val j) ↔ _
    rw [clip]
    rfl
  obtain ⟨ref,scope,_⟩:=actual_spin_the_open_spherical_end_produces_its_reference_from_the_true_chart_and_original_marked_angular_stars_alone P V b D L ang lab marked g src fwd back
  have read (w:B) (j:J):k w∈(A.chart (owner j)).source ↔ 0<(ang w).val j:=by
    rw [mark]
    change (∀i∈({j}:Finset J),0<(e (r (D.symm (w,ht)).val)).val i) ↔ _
    rw [clip,D.apply_symm_apply]
    simp
  let mid:=fun f=>ang.symm (actualSpinNativeBarycenterOnItsOriginalSimplex L (Finset.univ.image (tri f)) (Finset.univ_nonempty.image _) (boundary f))
  obtain ⟨book⟩:=actual_spin_a_marked_boundary_sphere_at_one_true_collar_height_produces_all_its_physical_edge_cells_and_the_complete_boundary_book P ref L ang k
    (fun w=>scope.symm ▸ (D.symm (w,ht)).property) owner read tri edge pair ordered flags flagged boundary
  have h (f:F): (e (r (k (mid f)))).val=actualSpinPhysicalFaceBarycenter (Finset.univ.image (tri f)):=by
    rw [show (k (mid f))=(D.symm (mid f,ht)).val from rfl,clip,D.apply_symm_apply]
    change (ang (ang.symm _)).val=_
    rw [ang.apply_symm_apply]
    rfl
  calc
    _=∑f,P.defect (owner (tri f 0)) (owner (tri f 1)) (owner (tri f 2)) (k (mid f)):=by
      apply Finset.sum_congr rfl
      intro f _
      exact actual_spin_the_true_face_obstruction_at_a_displaced_spherical_height_is_the_original_clipped_core_charge r inc right H fixed K e P smooth owner mark (tri f) (fb f) _ (h f)
    _=0:=actual_spin_the_closed_physical_collar_face_cycle_has_zero_obstruction_using_its_own_external_frame P _ _ book

#print axioms actual_spin_the_spherical_end_gives_zero_native_boundary_charge_from_its_true_angular_marking_at_a_single_height
end
end EMClassification.Tod3.SpinObstruction