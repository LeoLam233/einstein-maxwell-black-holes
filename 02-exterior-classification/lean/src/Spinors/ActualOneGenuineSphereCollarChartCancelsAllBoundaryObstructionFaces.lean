import integration_tod3.SpinActualPhysicalQuaternionDefectEvaluatesToZeroOnEveryNativeTetrahedron

/-! One smooth cylindrical S² collar fits in a spatial annulus chart.
In that genuine reference chart the defect of the original prelift,
not a prescribed w₂, vanishes on the entire boundary surface cycle:
transport each actual quaternion relative sign to its physical edge
point, then cancel the two face incidences of each edge. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function SpinClifford Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

def actualSpinOrientedTriangleEdges {M:Type*} (v:Fin 3→M) : Fin 3→Fin 2→M :=
  ![![v 1,v 2],![v 0,v 1],![v 0,v 2]]

theorem actual_spin_physically_framed_collar_makes_the_native_face_obstruction_sum_zero
    {M F E:Type*} [TopologicalSpace M] [Fintype F] [Fintype E]
    {A:ActualSpatialMetricAtlas M} (L:ActualC30RMarkedSpinPrelift A)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (anchor:M) (tri:F→Fin 3→M) (facePoint:F→M) (edge:F→Fin 3→E)
    (pair:E→Fin 2→M) (edgePoint:E→M) (cell:F→Fin 3→Set M)
    (ordered:∀f i,pair (edge f i)=actualSpinOrientedTriangleEdges (tri f) i)
    (connected:∀f i,IsPreconnected (cell f i))
    (shared:∀f i,facePoint f∈cell f i ∧ edgePoint (edge f i)∈cell f i)
    (chart:∀f i x,x∈cell f i→x∈(A.chart anchor).source ∧
      x∈(A.chart (pair (edge f i) 0)).source ∧ x∈(A.chart (pair (edge f i) 1)).source)
    (twice:(F×Fin 3)≃(E×Fin 2)) (mark:∀x,(twice x).1=edge x.1 x.2) :
    (∑f,L.defect (tri f 0) (tri f 1) (tri f 2) (facePoint f))=0 := by
  let h:=fun e=>L.defect anchor (pair e 0) (pair e 1) (edgePoint e)
  have one (f:F) : L.defect (tri f 0) (tri f 1) (tri f 2) (facePoint f)=∑i:Fin 3,h (edge f i) := by
    let x:=facePoint f
    have sign (i:Fin 3) : L.defect anchor (actualSpinOrientedTriangleEdges (tri f) i 0)
        (actualSpinOrientedTriangleEdges (tri f) i 1) x=h (edge f i) := by
      have s:=actual_spin_real_triple_defect_constant_between_physical_points L smooth anchor
        (pair (edge f i) 0) (pair (edge f i) 1) (cell f i) (connected f i) (chart f i)
        x (edgePoint (edge f i)) (shared f i).1 (shared f i).2
      change _=L.defect anchor (pair (edge f i) 0) (pair (edge f i) 1) (edgePoint (edge f i))
      calc
        _=L.defect anchor (pair (edge f i) 0) (pair (edge f i) 1) x:=by rw [ordered]
        _=_:=s
    have source (i:Fin 3) (j:Fin 2) : x∈(A.chart (actualSpinOrientedTriangleEdges (tri f) i j)).source := by
      have w:=chart f i x (shared f i).1
      rw [ordered] at w
      fin_cases j
      · exact w.2.1
      · exact w.2.2
    have rd:=L.actual_reference_chart_trivializes_restricted_defect
      (chart f 0 x (shared f 0).1).1 (source 1 0) (source 0 0) (source 0 1)
    rw [Fin.sum_univ_three,←sign 0,←sign 1,←sign 2];exact rd
  calc
    _=∑f,∑i:Fin 3,h (edge f i) := Finset.sum_congr rfl (fun f _=>one f)
    _=∑x:F×Fin 3,h (edge x.1 x.2) := (Fintype.sum_prod_type (fun x:F×Fin 3=>h (edge x.1 x.2))).symm
    _=∑x:E×Fin 2,h x.1 := by
      have eq:=twice.sum_comp (fun x:E×Fin 2=>h x.1)
      simpa only [mark] using eq
    _=0 := by rw [Fintype.sum_prod_type];simp only [Fin.sum_univ_two,ActualDualWalk.zmod_two_add_self,Finset.sum_const_zero]

#print axioms actual_spin_physically_framed_collar_makes_the_native_face_obstruction_sum_zero
end
end EMClassification.Tod3.SpinObstruction