import integration_tod3.SpinActualShrinkingEachOwnGaussChartKeepsLiterallyItsOriginalFieldsAndWholeDistinguishedADMWindow
import integration_tod3.SpinActualTheOneRealRankedCappedMeshProducesTheOriginalOrientedSpinLiftAndExactRestrictedChartsR2

/-! The smooth Spin lift should not demand simply connected sources
from an arbitrary presentation of the already constructed Gauss
book. Take the actual open ball of each point inside its own
measuring chart. The whole native ADM chart is untouched, the old
orientation and closed form are literal restrictions, and no metric,
current, Gauss row, or threshold jet is chosen a second time. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinClifford PairedGeometry RestHarmonic
open SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpaceModel X] [IsManifold CutModel ∞ X]
variable [MeasurableSpace X] [BorelSpace X] [Nonempty X] [SecondCountableTopology X]

theorem the_original_gauss_book_owns_simply_connected_physical_chart_rooms_without_changing_any_field_or_its_entire_actual_adm_chart
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A) (ADMpoint : X)
    (endSC : SimplyConnectedSpace (A.chart ADMpoint).source)
    {t R : X→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (hand : ∀p,o.sign p (A.chart p p)=G.sigma p)
    (fw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source)
    (bw : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ∃ (B : ActualSpatialMetricAtlas X) (o' : RestActualSpatialClosedOrientedTwo B)
      (E' Z' : RestActualSpatialDivergenceField B)
      (G' : ActualUnreflectedPhysicalPairedGeometry t R E' Z') (G₁' : ActualHorizontalPairedFirstGeometry G'),
      B.chart ADMpoint=A.chart ADMpoint ∧ B.volume=A.volume ∧
      (∀p,SimplyConnectedSpace (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p) (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
      (∀p z,z∈(B.chart p).target → o'.sign p z*o'.sign p z=1) ∧
      (∀p z,z∈(B.chart p).target→∀ a b,B.metric p z a b=B.metric p z b a) ∧
      (∀p z,z∈(B.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p z) v) ∧
      (∀p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) ∧
      (∀p,(B.chart p).source⊆(A.chart p).source ∧ (B.chart p).target⊆(A.chart p).target) ∧
      B.metric=A.metric ∧ o'.sign=o.sign ∧ o'.form=o.form ∧
      (∀p,o'.sign p (B.chart p p)=G'.sigma p) ∧
      G'.S=G.S ∧ G'.sigma=G.sigma ∧ G'.fE=G.fE ∧ G'.X=G.X ∧
      G'.db=G.db ∧ G'.b=G.b ∧ G₁'.K=G₁.K ∧
      E'.vector=E.vector ∧ Z'.vector=Z.vector ∧ E'.divergence=E.divergence ∧ Z'.divergence=Z.divergence := by
  classical
  obtain ⟨O,op,own,whole,adm,ball,sub⟩ :=
    actual_spin_every_original_measuring_point_has_its_own_ball_room_while_the_distinguished_ADM_chart_stays_uncut A ADMpoint
  let B := A.physicalSameMetricRoomRestrictions O op own
  let o' := actualSpinRestrictTheOldOrientationAndClosedFormToItsOwnMeshCharts o (C:=B) id O (fun _=>rfl)
  let E' := actualSpinOriginalCurrentInItsOwnRestrictedGaussCharts O op own E
  let Z' := actualSpinOriginalCurrentInItsOwnRestrictedGaussCharts O op own Z
  obtain ⟨G',G₁',S,H,fE,shift,db,rho,KH,exactRows,e,z,de,dz⟩ :=
    actual_spin_shrinking_each_own_physical_gauss_chart_preserves_its_two_real_currents_and_entire_native_gauss_and_threshold_first_book
      O op own G G₁
  have sc (p : X) : SimplyConnectedSpace (B.chart p).source := by
    by_cases h : p=ADMpoint
    · subst p
      rw [show B.chart ADMpoint=A.chart ADMpoint from adm]
      exact endSC
    · obtain ⟨r,hr,eq⟩ := ball p h
      let L : (B.chart p).source≃ₜ Metric.ball (A.chart p p) r :=
        (B.chart p).toHomeomorphSourceTarget.trans (Homeomorph.setCongr eq)
      letI : ContractibleSpace (Metric.ball (A.chart p p) r) :=
        (convex_ball _ _).contractibleSpace ⟨A.chart p p,Metric.mem_ball_self hr⟩
      exact L.toHomotopyEquiv.simplyConnectedSpace
  have ss (p : X) : (B.chart p).source⊆(A.chart p).source := by
    change ((A.chart p).restr (O p)).source⊆(A.chart p).source
    rw [OpenPartialHomeomorph.restr_source]
    exact inter_subset_left
  have ts (p : X) : (B.chart p).target⊆(A.chart p).target := sub p
  have co (p : X) : (B.chart p : X→SpaceModel)=A.chart p := (exactRows p).2.1
  have ci (p : X) : ((B.chart p).symm : SpaceModel→X)=(A.chart p).symm := (exactRows p).2.2
  have tEq : B.transition=A.transition :=
    (A.physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged O op own).2.2.2
  have inOverlap (p q : X) : (B.spinOverlap p q : Set SpaceModel)⊆(A.spinOverlap p q : Set SpaceModel) := by
    intro y hy
    refine ⟨ts p hy.1,ss q ?_⟩
    rw [←ci p]
    exact hy.2
  have m (p : X) : o'.sign p (B.chart p p)=G'.sigma p := by
    change o.sign p ((B.chart p : X→SpaceModel) p)=G'.sigma p
    rw [co p,H]
    exact hand p
  refine ⟨B,o',E',Z',G',G₁',adm,
    A.actual_physical_same_metric_on_subordinate_star_rooms_has_the_same_full_global_riemannian_volume O op own,
    sc,?_,?_,?_,?_,?_,?_,fun p=>⟨ss p,ts p⟩,rfl,rfl,rfl,m,S,H,fE,shift,db,rho,KH,e,z,de,dz⟩
  · intro p
    rw [co p]
    exact (fw p).mono (ss p)
  · intro p
    rw [ci p]
    exact (bw p).mono (ts p)
  · exact fun p y h=>unit p y (ts p h)
  · exact fun p y h=>sym p y (ts p h)
  · exact fun p y h=>pos p y (ts p h)
  · intro p q
    rw [tEq]
    exact (diff p q).mono (inOverlap p q)

#print axioms the_original_gauss_book_owns_simply_connected_physical_chart_rooms_without_changing_any_field_or_its_entire_actual_adm_chart
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
