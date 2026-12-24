import integration_tod3.SpinActualEveryFiniteFamilyOfOriginalCollarsStronglyRetractsSimultaneouslyToTheTrueCore
import integration_tod3.SpinActualBarycentricCoreStarsStayContractibleOnTheNoncompactPhysicalCollars
import integration_tod3.SpinActualTriangulatedNativeOrbitChartsHaveGenuineSimplyConnectedWrittenOverlaps

/-! The actual finite end cylinders fix every core projection point.
A true smooth atlas whose labels are the marks of this real compact
core therefore has genuine good pair domains even in the infinite
tails. Their spin pre-lifts use the orientation of the original DOC
and the very same horizontal metric, with no good-cover or frame
hypothesis about the noncompact orbit. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff Manifold BigOperators unitInterval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000

def actualSpinMarkedOriginalTruncationProjection {X Y ι:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (C:ι→ActualTopologicalProductCollar X Y) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J:Finset ι):
    ContinuousMap X (actualCollarTruncationCore C b J):=
  (actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point C b hb sep J).choose

theorem actual_spin_actual_written_chart_overlaps_of_a_collared_marked_core_are_genuinely_simply_connected
    {X Y ι V:Type*} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] [DecidableEq V]
    (C:ι→ActualTopologicalProductCollar X Y) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J:Finset ι)
    (K:Set (Finset V)) (e:actualCollarTruncationCore C b J≃ₜactualSpinBarycentricUnderlying K)
    (A:ActualSpatialMetricAtlas X) (label:X→V)
    (mark:∀p,(A.chart p).source= (actualSpinMarkedOriginalTruncationProjection C b hb sep J) ⁻¹' actualSpinPhysicalOpenStar K e {label p}) :
    (∀x,(actualSpinMarkedOriginalTruncationProjection C b hb sep J x).val=actualSpinOriginalSimultaneousCutoffPoint C b hb J x) ∧
      ∀p q,Nonempty (A.spinOverlap p q) → SimplyConnectedSpace (A.spinOverlap p q) := by
  let old:=actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point C b hb sep J
  let r:=actualSpinMarkedOriginalTruncationProjection C b hb sep J
  let inc:ContinuousMap (actualCollarTruncationCore C b J) X:=⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨same,right,H,fixed⟩:=old.choose_spec
  refine ⟨same,?_⟩
  intro p q ne
  let T:=actualSpinWrittenMetricOverlapIsTheActualPhysicalOpenIntersection A p q
  let t:Finset V:={label p,label q}
  let B:=r ⁻¹' actualSpinPhysicalOpenStar K e t
  have eq:(A.chart p).source∩(A.chart q).source=B:=by rw [mark,mark];ext x;simp [r,B,actualSpinPhysicalOpenStar,t]
  obtain ⟨x⟩:=ne
  have h:B.Nonempty:=⟨(T x).val,eq ▸ (T x).property⟩
  obtain ⟨_,ct,_,_⟩:=actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior
    r inc right H fixed K e t (Finset.insert_nonempty ..) h
  let _ : ContractibleSpace ↥((A.chart p).source∩(A.chart q).source:Set X):=eq.symm ▸ ct
  let _ : ContractibleSpace (A.spinOverlap p q):=T.contractibleSpace
  infer_instance

theorem actual_spin_the_original_four_dimensional_DOC_controls_the_true_horizontal_prelifts_down_every_physical_end
    {M S Y ι V:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y] [Fintype V] [DecidableEq V]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ι→ActualTopologicalProductCollar (OrbitSpace H.flow H.outside) Y) (b:ι→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set (OrbitSpace H.flow H.outside)) ((C j).U:Set (OrbitSpace H.flow H.outside)))) (J:Finset ι)
    (K:Set (Finset V)) (e:actualCollarTruncationCore C b J≃ₜactualSpinBarycentricUnderlying K)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (label:OrbitSpace H.flow H.outside→V)
    (mark:∀p,(A.chart p).source=(actualSpinMarkedOriginalTruncationProjection C b hb sep J) ⁻¹' actualSpinPhysicalOpenStar K e {label p})
    (sym:∀q y,y∈(A.chart q).target→∀i j,A.metric q y i j=A.metric q y j i)
    (pos:∀q y,y∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ∃(o:RestActualSpatialClosedOrientedTwo A) (F:ActualC30RMarkedSpinPrelift A),
      (∀q y,y∈(A.chart q).target→ o.sign q y*o.sign q y=1) ∧
      ∀q y,F.coframe q y=actualPhysicalOrientedSpinCoframe (o.sign q y) (A.metric q y) :=
  actual_spin_actual_original_orbit_metric_determines_its_physical_prelifts_on_all_good_pairs H D A sym pos smooth
    (actual_spin_actual_written_chart_overlaps_of_a_collared_marked_core_are_genuinely_simply_connected C b hb sep J K e A label mark).2

#print axioms actual_spin_actual_written_chart_overlaps_of_a_collared_marked_core_are_genuinely_simply_connected
#print axioms actual_spin_the_original_four_dimensional_DOC_controls_the_true_horizontal_prelifts_down_every_physical_end
end
end EMClassification.Tod3.SpinObstruction