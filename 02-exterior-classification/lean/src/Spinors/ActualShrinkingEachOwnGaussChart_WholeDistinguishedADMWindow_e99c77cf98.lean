import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart
import integration_tod3.SpinActualRestrictingTheTrueHorizontalPhysicalAtlasToSmallStarRoomsPreservesAllMetricReadsVolumeAndTheUncutADMChart

/-! Topological trivializations may shrink a chart but must not choose a
different measuring chart for an original Gauss point. Restrict the domain of
each point's *own* physical chart. Every written scalar/current/tensor germ,
every measured frame, the full threshold first jet, and the actual volume
are then literal restrictions, with no physical payoff to prove again. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7600000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

private theorem originalWrittenTargetSubset
    (O : M → Set M) (op : ∀ p, IsOpen (O p)) (own : ∀ p, p∈O p) (p : M) :
    ((A.physicalSameMetricRoomRestrictions O op own).chart p).target ⊆ (A.chart p).target := by
  change ((A.chart p).restr (O p)).target ⊆ (A.chart p).target
  rw [OpenPartialHomeomorph.restr_target]
  exact inter_subset_left

def actualSpinOriginalCurrentInItsOwnRestrictedGaussCharts
    (O : M → Set M) (op : ∀ p, IsOpen (O p)) (own : ∀ p, p∈O p)
    (E : RestActualSpatialDivergenceField A) :
    RestActualSpatialDivergenceField (A.physicalSameMetricRoomRestrictions O op own) where
  vector := E.vector
  divergence := E.divergence
  divContinuous := E.divContinuous
  smooth p := (E.smooth p).mono (originalWrittenTargetSubset O op own p)
  changes p q x hx := by
    change x∈((A.chart p).restr (O p)).source ∧ x∈((A.chart q).restr (O q)).source at hx
    rw [OpenPartialHomeomorph.restr_source,OpenPartialHomeomorph.restr_source] at hx
    rw [(A.physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged O op own).2.2.2]
    simpa only [ActualSpatialMetricAtlas.physicalSameMetricRoomRestrictions,
      OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply] using
      E.changes p q x ⟨hx.1.1,hx.2.1⟩
  actual_div p y hy := by
    simpa only [ActualSpatialMetricAtlas.physicalSameMetricRoomRestrictions,OpenPartialHomeomorph.restr_symm_apply] using
      E.actual_div p y (originalWrittenTargetSubset O op own p hy)

theorem actual_spin_shrinking_each_own_physical_gauss_chart_preserves_its_two_real_currents_and_entire_native_gauss_and_threshold_first_book
    (O : M → Set M) (op : ∀ p, IsOpen (O p)) (own : ∀ p, p∈O p)
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (F : ActualHorizontalPairedFirstGeometry G) :
    let B := A.physicalSameMetricRoomRestrictions O op own
    let E' := actualSpinOriginalCurrentInItsOwnRestrictedGaussCharts O op own E
    let Z' := actualSpinOriginalCurrentInItsOwnRestrictedGaussCharts O op own Z
    ∃ G' : ActualUnreflectedPhysicalPairedGeometry t R E' Z',
      ∃ F' : ActualHorizontalPairedFirstGeometry G',
        G'.S=G.S ∧ G'.sigma=G.sigma ∧ G'.fE=G.fE ∧ G'.X=G.X ∧
        G'.db=G.db ∧ G'.b=G.b ∧ F'.K=F.K ∧
        (∀ p,B.metric p=A.metric p ∧ (B.chart p : M→SpaceModel) = A.chart p ∧
          ((B.chart p).symm : SpaceModel→M)=(A.chart p).symm) ∧
        E'.vector=E.vector ∧ Z'.vector=Z.vector ∧ E'.divergence=E.divergence ∧ Z'.divergence=Z.divergence := by
  intro B E' Z'
  let G' : ActualUnreflectedPhysicalPairedGeometry t R E' Z' := {
    S := G.S
    fE := G.fE
    X := G.X
    db := G.db
    b := G.b
    divE := G.divE
    divc := G.divc
    sigma := G.sigma
    sign := G.sign
    threshold := G.threshold
    curvature := G.curvature
    electric := G.electric
    rotation := G.rotation
    mix := G.mix
    dbExact := G.dbExact
    divExact := G.divExact
    divCurvatureZero := G.divCurvatureZero
    electricStarDiv := G.electricStarDiv
    GaussSame := G.GaussSame }
  let F' : ActualHorizontalPairedFirstGeometry G' := {
    K := F.K
    Ksym := F.Ksym
    Ktrace := F.Ktrace
    Ksq := F.Ksq
    pSmooth := fun p=>(F.pSmooth p).mono (originalWrittenTargetSubset O op own p)
    nSmooth := fun p=>(F.nSmooth p).mono (originalWrittenTargetSubset O op own p)
    potential := F.potential
    lapse := F.lapse }
  exact ⟨G',F',rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun _=>⟨rfl,rfl,rfl⟩),rfl,rfl,rfl,rfl⟩

/-! Restrict only domains. Each ordinary measuring chart gets one actual
Euclidean ball around its own old center; the distinguished ADM chart is
literally left complete. We do not need a finite subcover of these balls. -/
theorem actual_spin_every_original_measuring_point_has_its_own_ball_room_while_the_distinguished_ADM_chart_stays_uncut
    (A : ActualSpatialMetricAtlas M) (endPoint : M) :
    ∃ (O : M→Set M) (op : ∀ p, IsOpen (O p)) (own : ∀ p,p∈O p),
      let C := A.physicalSameMetricRoomRestrictions O op own
      (A.chart endPoint).source=O endPoint ∧ C.chart endPoint=A.chart endPoint ∧
      (∀ p,p≠endPoint→∃ r : ℝ,0<r ∧
        (C.chart p).target=Metric.ball (A.chart p p) r) ∧
      ∀ p, (C.chart p).target ⊆ (A.chart p).target := by
  classical
  have nb (p : M) : ∃ r : ℝ,0<r ∧ Metric.ball (A.chart p p) r ⊆ (A.chart p).target :=
    Metric.isOpen_iff.mp (A.chart p).open_target _ ((A.chart p).map_source (A.memSource p))
  choose r positive inside using nb
  let V (p : M) : Set SpaceModel :=
    if p=endPoint then (A.chart p).target else Metric.ball (A.chart p p) (r p)
  have Vopen (p : M) : IsOpen (V p) := by
    by_cases h : p=endPoint
    · simp only [V,if_pos h]
      exact (A.chart p).open_target
    · simp only [V,if_neg h]
      exact Metric.isOpen_ball
  have incl (p : M) : V p ⊆ (A.chart p).target := by
    by_cases h : p=endPoint
    · simp [V,h]
    · simpa only [V,if_neg h] using inside p
  have pv (p : M) : A.chart p p ∈ V p := by
    by_cases h : p=endPoint
    · simpa only [V,if_pos h] using (A.chart p).map_source (A.memSource p)
    · simpa only [V,if_neg h] using Metric.mem_ball_self (positive p)
  let O (p : M) := (A.chart p).source ∩ (A.chart p) ⁻¹' V p
  have op (p : M) : IsOpen (O p) :=
    (A.chart p).continuousOn.isOpen_inter_preimage (A.chart p).open_source (Vopen p)
  have own (p : M) : p∈O p := ⟨A.memSource p,pv p⟩
  let C := A.physicalSameMetricRoomRestrictions O op own
  have endRoom : O endPoint=(A.chart endPoint).source := by
    ext x
    refine ⟨fun hx=>hx.1,fun hx=>⟨hx,?_⟩⟩
    change A.chart endPoint x ∈ V endPoint
    simpa only [V,if_pos rfl] using (A.chart endPoint).map_source hx
  have target (p : M) : (C.chart p).target=V p := by
    change ((A.chart p).restr (O p)).target=V p
    rw [OpenPartialHomeomorph.restr_target,(op p).interior_eq]
    ext y
    constructor
    · rintro ⟨hy,_,h⟩
      change A.chart p ((A.chart p).symm y)∈V p at h
      rwa [(A.chart p).right_inv hy] at h
    · intro hy
      have h := incl p hy
      refine ⟨h,(A.chart p).map_target h,?_⟩
      change A.chart p ((A.chart p).symm y)∈V p
      rwa [(A.chart p).right_inv h]
  refine ⟨O,op,own,endRoom.symm,?_,?_,?_⟩
  · exact (A.physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged O op own).2.1
      endPoint (by rw [endRoom])
  · intro p hp
    exact ⟨r p,positive p,(target p).trans (if_neg hp)⟩
  · intro p
    rw [target]
    exact incl p

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem actual_spin_the_original_measured_gauss_rooms_may_be_shrunk_without_losing_one_true_whole_ADM_chart_or_changing_the_physical_volume
    (O : M→Set M) (op : ∀ p, IsOpen (O p)) (own : ∀ p,p∈O p)
    (endPoint : M) (entire : (A.chart endPoint).source ⊆ O endPoint) :
    let B := A.physicalSameMetricRoomRestrictions O op own
    B.chart endPoint=A.chart endPoint ∧ B.metric endPoint=A.metric endPoint ∧ B.volume=A.volume := by
  intro B
  exact ⟨(A.physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged O op own).2.1
    endPoint entire,rfl,A.actual_physical_same_metric_on_subordinate_star_rooms_has_the_same_full_global_riemannian_volume O op own⟩

#print axioms actual_spin_every_original_measuring_point_has_its_own_ball_room_while_the_distinguished_ADM_chart_stays_uncut
#print axioms actualSpinOriginalCurrentInItsOwnRestrictedGaussCharts
#print axioms actual_spin_shrinking_each_own_physical_gauss_chart_preserves_its_two_real_currents_and_entire_native_gauss_and_threshold_first_book
#print axioms actual_spin_the_original_measured_gauss_rooms_may_be_shrunk_without_losing_one_true_whole_ADM_chart_or_changing_the_physical_volume
end
end EMClassification.Tod3.SpinEnd