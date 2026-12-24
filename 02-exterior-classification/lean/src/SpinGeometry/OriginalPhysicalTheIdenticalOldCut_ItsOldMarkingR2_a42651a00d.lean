import C30RSeatSpin.OriginalPhysicalTheSameLocalBoundarySpinCocycleErasesTheNativeSingularObstructionOnItsOwnActualCompactCutBoundaryR2

/-! A cut level has one physical set of events, even if the angle
recorded by the original degree count uses a different time phase.
Reparameterizing that same level pulls back its local Spin
comparisons, which are continuous. No derivative of the old
topological phase, and no new physical metric, is needed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology SpinClifford PairedGeometry RestHarmonic
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem two_actual_continuous_injective_writers_of_the_identical_compact_cut_level_are_matched_by_its_own_event_preserving_homeomorphism
    [T2Space X] [CompactSpace Y] [CompactSpace Z]
    (f : C(Y,X)) (g : C(Z,X)) (fi : Injective f) (gi : Injective g) (same : range f=range g) :
    ∃ e : Y≃ₜZ,∀ y,g (e y)=f y := by
  let F := Equiv.ofInjective f fi
  let G := Equiv.ofInjective g gi
  have fc : Continuous F := f.continuous.subtype_mk _
  have gc : Continuous G := g.continuous.subtype_mk _
  let a := fc.homeoOfEquivCompactToT2
  let b := gc.homeoOfEquivCompactToT2
  let q := Homeomorph.setCongr same
  refine ⟨a.trans (q.trans b.symm),?_⟩
  intro y
  have e := congrArg Subtype.val (b.apply_symm_apply (q (a y)))
  exact e

theorem the_actual_continuous_spin_of_a_genuine_smooth_cut_angle_returns_to_the_same_old_marking_at_each_identical_event
    {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
    (f : C(Y,X)) (g : C(Z,X)) (e : Y≃ₜZ) (same : ∀ y,g (e y)=f y)
    (L : ActualOriginalLocalBoundarySpinFrames A o g Z) :
    Nonempty (ActualOriginalLocalBoundarySpinFrames A o f Y) := by
  let V (i : Y) : Set Y := e ⁻¹' L.U (e i)
  have value (i : Y) (y : Y) (hy : y∈V i) : e y∈L.U (e i) := hy
  refine ⟨{
    U := V
    open_U := fun i=>(L.open_U (e i)).preimage e.continuous
    cover := ?_
    mat := fun i p y=>L.mat (e i) p (e y)
    cont := ?_
    ortho := ?_
    det := ?_
    chart := ?_
    spin := fun i j y=>L.spin (e i) (e j) (e y)
    spin_cont := fun i j=>(L.spin_cont (e i) (e j)).comp e.continuous.continuousOn (fun _ v=>⟨v.1,v.2⟩)
    spin_norm := fun i j y hi hj=>L.spin_norm (e i) (e j) (e y) hi hj
    comparison := ?_
    spin_cocycle := fun i j k y hi hj hk=>L.spin_cocycle (e i) (e j) (e k) (e y) hi hj hk }⟩
  · intro y
    obtain ⟨j,hj⟩ := L.cover (e y)
    refine ⟨e.symm j,?_⟩
    change e y∈L.U (e (e.symm j))
    rwa [e.apply_symm_apply]
  · intro i p
    exact (L.cont (e i) p).comp e.continuous.continuousOn
      (fun y v=>⟨v.1,by change g (e y)∈(A.chart p).source; rw [same]; exact v.2⟩)
  · intro i p y hi hp
    exact L.ortho (e i) p (e y) (value i y hi) (by rwa [same])
  · intro i p y hi hp
    exact L.det (e i) p (e y) (value i y hi) (by rwa [same])
  · intro i p q y hi hp hq
    rw [←same y]
    exact L.chart (e i) p q (e y) (value i y hi) (by rwa [same]) (by rwa [same])
  · intro i j p y hi hj hp
    exact L.comparison (e i) (e j) p (e y) hi hj (by rwa [same])

theorem the_true_local_spin_calculated_on_any_genuine_smooth_writer_of_the_same_physical_cut_level_is_already_on_the_original_marked_boundary
    [T2Space X] [CompactSpace Y] [CompactSpace Z]
    {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
    (f : C(Y,X)) (g : C(Z,X)) (fi : Injective f) (gi : Injective g) (same : range f=range g)
    (L : ActualOriginalLocalBoundarySpinFrames A o g Z) :
    Nonempty (ActualOriginalLocalBoundarySpinFrames A o f Y) := by
  obtain ⟨e,h⟩ := two_actual_continuous_injective_writers_of_the_identical_compact_cut_level_are_matched_by_its_own_event_preserving_homeomorphism f g fi gi same
  exact the_actual_continuous_spin_of_a_genuine_smooth_cut_angle_returns_to_the_same_old_marking_at_each_identical_event f g e h L

#print axioms the_true_local_spin_calculated_on_any_genuine_smooth_writer_of_the_same_physical_cut_level_is_already_on_the_original_marked_boundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
