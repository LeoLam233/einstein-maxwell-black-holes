import integration_tod3.SpinActualTheOriginalCapStarSelectionKeepsEachExactPhysicalPartialHomeomorphismR2
import integration_tod3.SpinActualTheGeometricClosedStarsAreExactlyTheUnionsOfTheSameNativeCofacesUnderTheRealization
import integration_tod3.SpinActualOneFilledRankedPhysicalMeshWithItOwnSphereLinksCorrectsItsTrueSameSpinLiftR2
import integration_tod3.SpinActualTheCapSpinAtlasAndTheOriginalGaussAtlasShareOnePhysicalLiftAndOneUnchangedADMFrame

/-! One actual subordinate finite mesh of the real capped orbit produces
one native spin bundle of the old physical metric. Its positive stars
have exact selected partial homeomorphisms, actual physical orientation,
and unchanged volume. Only the geometric finite mesh and its own links
are used; there is no chosen mod-two primitive or second topology input. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Topology MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 23500000

variable {M I J : Type*} [TopologicalSpace M] [Fintype J] [LinearOrder J]

private theorem actualSpinRestrictedChartTargetSub
    {A C : ActualSpatialMetricAtlas M} {r : M→M} {W : M→Set M}
    (mark : ∀ p,C.chart p=(A.chart (r p)).restr (W p)) (p : M) :
    (C.chart p).target ⊆ (A.chart (r p)).target := by
  rw [mark,OpenPartialHomeomorph.restr_target]
  exact inter_subset_left

private theorem actualSpinRestrictedChartSourceSub
    {A C : ActualSpatialMetricAtlas M} {r : M→M} {W : M→Set M}
    (mark : ∀ p,C.chart p=(A.chart (r p)).restr (W p)) (p : M) :
    (C.chart p).source ⊆ (A.chart (r p)).source := by
  rw [mark,OpenPartialHomeomorph.restr_source]
  exact inter_subset_left

def actualSpinRestrictTheOldOrientationAndClosedFormToItsOwnMeshCharts
    {A C : ActualSpatialMetricAtlas M} (o : RestActualSpatialClosedOrientedTwo A)
    (r : M→M) (W : M→Set M) (mark : ∀ p,C.chart p=(A.chart (r p)).restr (W p)) :
    RestActualSpatialClosedOrientedTwo C where
  form p := o.form (r p)
  smoothForm p i j := (o.smoothForm (r p) i j).mono (actualSpinRestrictedChartTargetSub mark p)
  skew p y h := o.skew (r p) y (actualSpinRestrictedChartTargetSub mark p h)
  sign p := o.sign (r p)
  signLocal p y h := o.signLocal (r p) y (actualSpinRestrictedChartTargetSub mark p h)
  signChange p q x h := by
    have s := o.signChange (r p) (r q) x
      ⟨actualSpinRestrictedChartSourceSub mark p h.1,actualSpinRestrictedChartSourceSub mark q h.2⟩
    have ch:C.transition p q=A.transition (r p) (r q):=by
      funext y
      simp only [ActualSpatialMetricAtlas.transition,mark,OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply]
    rw [ch,mark p,mark q]
    simpa only [OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply] using s
  physicalPull p q x h := by
    have s := o.physicalPull (r p) (r q) x
      ⟨actualSpinRestrictedChartSourceSub mark p h.1,actualSpinRestrictedChartSourceSub mark q h.2⟩
    have ch:C.transition p q=A.transition (r p) (r q):=by
      funext y
      simp only [ActualSpatialMetricAtlas.transition,mark,OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply]
    rw [ch,mark p,mark q]
    simpa only [OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply] using s
  closed p y h := o.closed (r p) y (actualSpinRestrictedChartTargetSub mark p h)

theorem actual_spin_the_subordinate_closed_physical_mesh_and_its_own_spherical_links_give_the_original_volume_and_genuine_oriented_quaternion_lift
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (D : ActualSpinOriginalEndFilling M I SpaceModel)
    [LocallyPathConnectedSpace D.Carrier] [SimplyConnectedSpace D.Carrier]
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (anchor : I→M) (tail : ∀ i,(D.tails i : Set M) ⊆ (A.chart (anchor i)).source)
    (unit : ∀ p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1)
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (K : Set (Finset J)) (e : D.Carrier≃ₜactualSpinBarycentricUnderlying K)
    (vertices : ∀ j,∃ s∈K,({j}:Finset J)⊆s)
    (down : ∀ s t : Finset J,t∈K→s⊆t→s.Nonempty→s∈K)
    (pure : ∀ s∈K,∃ t : ActualSpinRankedNativeCell K 4,s⊆t.val)
    (zeroSphere : ∀ f : ActualSpinRankedNativeCell K 3,
      Nonempty (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K f.val)≃Fin 2))
    (circle : ∀ z : ActualSpinRankedNativeCell K 2,
      PreconnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K z.val)))
    (sphere : ∀ v : ActualSpinRankedNativeCell K 1,
      LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)) ∧
      SimplyConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)))
    (subordinate : ∀ j,(∃ p,e ⁻¹' actualSpinClosedGeometricVertexStar K j ⊆ D.old '' (A.chart p).source) ∨
      ∃ i,e ⁻¹' actualSpinClosedGeometricVertexStar K j ⊆ range (D.cap i)) :
    ∃ (B : ActualSpatialMetricAtlas M) (L : ActualC30RMarkedSpinLift B) (r : M→M) (W : M→Set M),
      (∀ p,B.chart p=(A.chart (r p)).restr (W p)) ∧
      (∀ p,B.metric p=A.metric (r p)) ∧ B.volume=A.volume ∧
      (∀ p y,L.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign (r p) y) (A.metric (r p) y)) := by
  classical
  let S : J→Set D.Carrier := fun j=>e ⁻¹' actualSpinClosedGeometricVertexStar K j
  have star (j : J) : IsClosed (S j) ∧ actualSpinPhysicalOpenStar K e {j} ⊆ S j :=
    actual_spin_an_actual_closed_native_vertex_star_is_closed_and_contains_its_whole_genuine_open_star K e j
  obtain ⟨C,owner,sel,mark,_,fixed,source,exactRestr,coord,gram,vol,center,_⟩ :=
    actual_spin_one_subordinate_filled_mesh_produces_the_exact_restrictions_of_its_selected_original_partial_homeomorphisms
      D A anchor tail K e vertices S (fun j=>(star j).1) (fun j=>(star j).2) subordinate
  let room := Sum.elim id anchor
  let r := fun p=>room (mark (sel p))
  let W := fun p=>D.old ⁻¹' actualSpinPhysicalOpenStar K e {sel p}
  let oC := actualSpinRestrictTheOldOrientationAndClosedFormToItsOwnMeshCharts o r W exactRestr
  have t (p : M) : (C.chart p).target ⊆ (A.chart (r p)).target := actualSpinRestrictedChartTargetSub exactRestr p
  have cu (p : M) (y : SpaceModel) (h : y∈(C.chart p).target) :
      oC.sign p y*oC.sign p y=1 := unit _ _ (t p h)
  have sy (p : M) (y : SpaceModel) (h : y∈(C.chart p).target) :
      ∀ i j,C.metric p y i j=C.metric p y j i := by rw [gram]; exact sym _ _ (t p h)
  have po (p : M) (y : SpaceModel) (h : y∈(C.chart p).target) :
      ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v := by rw [gram]; exact pos _ _ (t p h)
  have sm (p q : M) : ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q) := by
    change ContDiffOn ℝ ∞ (actualSpinAnnularForward (C.chart p) (C.chart q))
      (actualSpinAnnularChartOverlap (C.chart p) (C.chart q))
    rw [exactRestr p,exactRestr q]
    exact actual_spin_two_literal_native_restrictions_have_their_original_entire_smooth_mixed_chart_change
      _ _ _ _ (smooth (r p) (r q))
  obtain ⟨P,co,_,constant⟩ := actual_spin_the_real_filled_star_cover_produces_one_physical_prelift_and_its_defects_are_constant_on_all_original_common_stars
    D.old D.old_openEmbedding D.added D.actual_original_image_missing_is_exactly_the_original_new_marked_centers
    K e mark center A C oC room owner sel fixed source coord cu sy po sm
  let b := e (D.old (Classical.choice (inferInstance : Nonempty M)))
  obtain ⟨u,hu,_⟩ := b.property
  obtain ⟨top,_⟩ := pure u hu
  let a : Fin 4 ↪o J := actualSpinOrderedNativeCell top
  have different : a 0 ≠ a 1 := a.injective.ne (by decide)
  let edgeVertices : Finset J := {a 0,a 1}
  have subset : edgeVertices ⊆ top.val := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]
      exact actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _
    · rw [Finset.mem_singleton.mp h]
      exact actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ _
  let edge : ActualSpinRankedNativeCell K 2 :=
    ⟨edgeVertices,down _ _ top.property.1 subset (Finset.insert_nonempty ..),Finset.card_pair different⟩
  letI : SimplyConnectedSpace (actualSpinBarycentricUnderlying K) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have qu : Topology.IsQuotientMap e := by
    apply Topology.isQuotientMap_iff_isClosed.mpr
    refine ⟨e.surjective,?_⟩
    intro s
    have rt : e.symm ⁻¹' (e ⁻¹' s)=s := by
      ext z
      change (e (e.symm z)∈s) ↔ z∈s
      rw [e.apply_symm_apply]
    constructor
    all_goals intro h
    all_goals first | exact h.preimage e.continuous | exact rt ▸ h.preimage e.symm.continuous
  letI : LocallyPathConnectedSpace (actualSpinBarycentricUnderlying K) := qu.locallyPathConnectedSpace
  have cover (x : M) : x∈(C.chart (owner (sel x))).source := by
    rw [source (owner (sel x)),fixed,←source x]
    exact C.memSource x
  have starSource (j : J) : (C.chart (owner j)).source=D.old ⁻¹' actualSpinPhysicalOpenStar K e {j} := by
    rw [source (owner j),fixed]
  obtain ⟨L,LV,frame⟩ := actual_spin_the_actual_old_prelift_on_one_filled_mesh_with_its_own_realized_spherical_links_has_a_genuine_original_global_spin_lift
    D.old D.actual_old_points_approach_every_new_end_center_through_the_very_same_true_polar_chart
    K e b down pure edge zeroSphere circle sphere C P owner sel cover starSource constant
  let B := C.actualSelectPhysicalCover owner sel cover
  refine ⟨B,L,r,W,?_,?_,LV.trans vol,?_⟩
  · intro p
    change C.chart (owner (sel p))=(A.chart (r p)).restr (W p)
    simpa only [r,W,fixed] using exactRestr (owner (sel p))
  · intro p
    change C.metric (owner (sel p))=A.metric (r p)
    simpa only [r,fixed] using gram (owner (sel p))
  · intro p y
    rw [frame,co,gram]
    change actualPhysicalOrientedSpinCoframe (o.sign (r (owner (sel p))) y)
      (A.metric (r (owner (sel p))) y)=_
    simp only [r,fixed]

#print axioms actualSpinRestrictTheOldOrientationAndClosedFormToItsOwnMeshCharts
#print axioms actual_spin_the_subordinate_closed_physical_mesh_and_its_own_spherical_links_give_the_original_volume_and_genuine_oriented_quaternion_lift
end
end EMClassification.Tod3.SpinObstruction