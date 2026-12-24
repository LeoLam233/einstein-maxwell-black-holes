import integration_tod3.SpinActualMarkedDefectTripleGerm
import integration_tod3.SpinActualRestrictedPhysicalVolume

/-! A finite good cover uses labels, but the metric-atlas interface is
indexed by every physical point. Reindex the labels by an actual
containing chart, without changing any coordinate components or the
global physical volume. The corrected spin transitions then extend
along this indexing without any additional overlap equations. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M J:Type*} [TopologicalSpace M]

def ActualSpatialMetricAtlas.actualSelectPhysicalCover (A:ActualSpatialMetricAtlas M)
    (owner:J→M) (sel:M→J) (covers:∀x,x∈(A.chart (owner (sel x))).source) : ActualSpatialMetricAtlas M where
  chart p:=A.chart (owner (sel p))
  memSource:=covers
  metric p:=A.metric (owner (sel p))
  metricPositive p:=A.metricPositive (owner (sel p))
  metricSmooth p:=A.metricSmooth (owner (sel p))
  transitionDiff p q:=A.transitionDiff (owner (sel p)) (owner (sel q))
  metricTransition p q:=A.metricTransition (owner (sel p)) (owner (sel q))

def ActualC30RMarkedSpinPrelift.actualSelectPhysicalCover {A:ActualSpatialMetricAtlas M}
    (F:ActualC30RMarkedSpinPrelift A) (owner:J→M) (sel:M→J) (covers:∀x,x∈(A.chart (owner (sel x))).source) :
    ActualC30RMarkedSpinPrelift (A.actualSelectPhysicalCover owner sel covers) where
  coframe p:=F.coframe (owner (sel p))
  coframeMetric p:=F.coframeMetric (owner (sel p))
  coframeSmooth p:=F.coframeSmooth (owner (sel p))
  lift p q:=F.lift (owner (sel p)) (owner (sel q))
  unit p q:=F.unit (owner (sel p)) (owner (sel q))
  physical p q:=F.physical (owner (sel p)) (owner (sel q))
  smoothScalar p q:=F.smoothScalar (owner (sel p)) (owner (sel q))
  smoothVector p q:=F.smoothVector (owner (sel p)) (owner (sel q))

theorem actual_spin_corrected_physical_label_cover_gives_one_original_marked_spin_lift
    {A:ActualSpatialMetricAtlas M} (F:ActualC30RMarkedSpinPrelift A)
    (owner:J→M) (sel:M→J) (covers:∀x,x∈(A.chart (owner (sel x))).source) (s:J→J→ZMod 2)
    (real:∀i j k x,x∈(A.chart (owner i)).source→x∈(A.chart (owner j)).source→x∈(A.chart (owner k)).source→
      F.defect (owner i) (owner j) (owner k) x=s j k+s i j+s i k) :
    ∃G:ActualC30RMarkedSpinLift (A.actualSelectPhysicalCover owner sel covers),
      (∀p,G.coframe p=F.coframe (owner (sel p))) ∧
      ∀p q x,G.lift p q x=actualSpinLiftSign (s (sel p) (sel q)) (F.lift (owner (sel p)) (owner (sel q)) x) := by
  let R:=F.actualSelectPhysicalCover owner sel covers
  let b:=fun p q=>s (sel p) (sel q)
  let W:=R.corrected_physical_marked_lift b (fun i j k x=>real (sel i) (sel j) (sel k) x)
  exact ⟨W,fun _=>rfl,fun _ _ _=>rfl⟩

theorem ActualSpatialMetricAtlas.actual_selected_label_cover_preserves_the_full_original_physical_volume
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (A:ActualSpatialMetricAtlas M) (owner:J→M) (sel:M→J) (covers:∀x,x∈(A.chart (owner (sel x))).source) :
    (A.actualSelectPhysicalCover owner sel covers).volume=A.volume := by
  let B:=A.actualSelectPhysicalCover owner sel covers
  let U:=fun x=>(B.chart x).source
  have op (p:M) : IsOpen (U p):=(B.chart p).open_source
  have all:univ⊆⋃p,U p:=fun x _=>mem_iUnion.mpr ⟨x,B.memSource x⟩
  obtain ⟨f,fc⟩:=isLindelof_univ.indexed_countable_subcover U op all
  ext S Smeas
  obtain ⟨P,Pm,Sb,dis,union⟩:=rayFlux_disjoint_borel_pieces S (U ∘ f) Smeas (fun n=>(op (f n)).measurableSet)
    (fun x _=>fc (mem_univ x))
  have rows (n:ℕ) : B.volume (P n)=A.volume (P n):=by
    rw [B.actual_spatial_volume_read_in_writing (f n) (Pm n) (Sb n),
      A.actual_spatial_volume_read_in_writing (owner (sel (f n))) (Pm n) (Sb n)]
    rfl
  calc
    _=B.volume (⋃n,P n):=by rw [union]
    _=∑'n,B.volume (P n):=measure_iUnion dis Pm
    _=∑'n,A.volume (P n):=tsum_congr rows
    _=_:=by rw [←measure_iUnion dis Pm,union]

#print axioms actual_spin_corrected_physical_label_cover_gives_one_original_marked_spin_lift
#print axioms ActualSpatialMetricAtlas.actual_selected_label_cover_preserves_the_full_original_physical_volume
end
end EMClassification.Tod3.SpinClifford
