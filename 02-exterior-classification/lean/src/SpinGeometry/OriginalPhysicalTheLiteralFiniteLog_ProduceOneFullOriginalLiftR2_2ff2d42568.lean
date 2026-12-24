import C30RSeatSpin.OriginalPhysicalTheActualDisjointCutAnglesTransferTheirOwnLocalSpinToOneOriginalBoundaryBeforeFilling
import C30RSeatSpin.OriginalPhysicalTheGenuineAnnularBoundaryCoordinatePaysItsNativeStableFrameInAllOriginalCharts
import C30RSeatSpin.OriginalPhysicalTheLiteralNativeLogEndRosterPaysEveryAngularCycleOnTheSameSlotOfItsActualCompactCut

/-! The outer boundary is already wholly inside the selected actual ADM
chart and reads one stable frame there. The different inner ends may
use different smooth angular parameters, but their local comparison
data have already returned to their own counted log levels. Assemble
those levels with the same compact cut, without an extra outer
angular chart, a supplied global boundary frame, or a triangulation
of the ambient three dimensional space. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem one_actual_adm_chart_containing_the_whole_original_outer_cut_already_supplies_its_true_local_spin_comparisons
    {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
    (f : C(Y,X)) (ADMpoint : X) (contains : ∀y,f y∈(A.chart ADMpoint).source)
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    Nonempty (ActualOriginalLocalBoundarySpinFrames A o f Y) := by
  obtain ⟨L,ct,orth,det,glue⟩ :=
    the_same_genuine_annular_reference_and_its_actual_regular_transition_differentials_pay_the_boundary_frame_in_every_native_old_chart
      (o:=o) f (A.chart ADMpoint) contains (diff ADMpoint) (fun p=>diff p ADMpoint) unit sym pos
  refine ⟨{
    U := fun _=>univ
    open_U := fun _=>isOpen_univ
    cover := fun y=>⟨y,mem_univ _⟩
    mat := fun _ p y=>L p y
    cont := fun _ p=>(ct p).mono inter_subset_right
    ortho := fun _ p y _ hp=>orth p y hp
    det := fun _ p y _ hp=>det p y hp
    chart := fun _ p q y _ hp hq=>glue p q y hp hq
    spin := fun _ _ _=>actualSpinQOne
    spin_cont := fun _ _=>continuousOn_const
    spin_norm := by intros; simp [nativeSpinQNorm,actualSpinQOne,dot]
    comparison := by
      intros
      rw [actual_native_quaternion_matrix_one,Matrix.mul_one]
    spin_cocycle := by
      intros
      apply Prod.ext
      · simp [nativeSpinQProduct,actualSpinQOne,dot]
      · funext a
        fin_cases a <;> simp [nativeSpinQProduct,actualSpinQOne,cross3,Matrix.vecHead,Matrix.vecTail] }⟩

variable [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
variable {I : Type*} {W : I→Type*} [∀i,TopologicalSpace (W i)] [Finite I]

theorem the_literal_actual_finite_log_roster_and_its_original_adm_cut_and_local_inner_angle_spin_give_the_whole_original_spin_and_uncut_frame
    {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}
    (E : ∀i,OpenPartialHomeomorph X (ℝ×W i))
    (a d b : I→ℝ)
    (tar : ∀i,(E i).target=Ioi (a i) ×ˢ (univ : Set (W i)))
    (ad : ∀i,a i≤d i) (db : ∀i,d i<b i)
    (closed : ∀i,∀h>d i,IsClosed {q|q∈(E i).source ∧ h≤(E i q).1})
    (sep : Pairwise (fun i j=>Disjoint (E i).source (E j).source))
    (compact : IsCompact (⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ)
    (outer : I) (ADMpoint : X)
    (af : ∀y : W outer,(E outer).symm (b outer,y)∈(A.chart ADMpoint).source)
    (inner : let C (i : I) := originalPhysicalLogCollarOfNativeChart (E i) (tar i) (ad i) (closed i)
      ∀ i,i≠outer→Nonempty (ActualOriginalLocalBoundarySpinFrames A o (actualOldAngularCutInclusion C b db i) (W i)))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p z,z∈(A.chart p).target → o.sign p z*o.sign p z=1)
    (sym : ∀p z,z∈(A.chart p).target→∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀p z,z∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p z,S.coframe p z=actualPhysicalOrientedSpinCoframe (o.sign p z) (A.metric p z)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  classical
  let F : Fintype I := Fintype.ofFinite I
  letI : Fintype I := F
  let J : Finset I := Finset.univ
  let C (i : I) := originalPhysicalLogCollarOfNativeChart (E i) (tar i) (ad i) (closed i)
  have disj : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)) :=
    fun _ _ ne=>(sep ne).mono (fun _ h=>h.1) (fun _ h=>h.1)
  have cutEqual : originalDistinctAngularEndCut C b J=(⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ := by
    ext q
    change (∀i∈J,q∈(C i).closedCore (b i)) ↔ _
    have formula (i : I) :=
      the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut (E i) (tar i) (ad i) (closed i) (db i)
    simp only [J,Finset.mem_univ,true_implies,mem_compl_iff,mem_iUnion,not_exists]
    have x (i : I) : q∈(C i).closedCore (b i) ↔ q∉originalNativeLogStrictDepth (E i) (b i) := by
      change q∈(originalPhysicalLogCollarOfNativeChart (E i) (tar i) (ad i) (closed i)).closedCore (b i) ↔ _
      rw [formula i] <;> rfl
    exact ⟨fun h i=>(x i).mp (h i),fun h i=>(x i).mpr (h i)⟩
  have cmp : IsCompact (originalDistinctAngularEndCut C b J) := cutEqual.symm ▸ compact
  have localB (i : J) : Nonempty (ActualOriginalLocalBoundarySpinFrames A o (actualOldAngularCutInclusion C b db i.val) (W i.val)) := by
    by_cases h : i.val=outer
    · let R (k : I) := ActualOriginalLocalBoundarySpinFrames A o (actualOldAngularCutInclusion C b db k) (W k)
      have one : Nonempty (R outer) :=
        one_actual_adm_chart_containing_the_whole_original_outer_cut_already_supplies_its_true_local_spin_comparisons
          _ ADMpoint (fun y=>af y) unit sym pos diff
      exact h.symm ▸ one
    · exact inner i.val h
  exact the_same_actual_disjoint_cuts_with_their_own_local_angle_lifts_supply_one_original_marked_spin_and_true_ADM_frame
    C b db disj J cmp (fun i=>Classical.choice (localB i)) connected unit sym pos diff ADMpoint

#print axioms one_actual_adm_chart_containing_the_whole_original_outer_cut_already_supplies_its_true_local_spin_comparisons
#print axioms the_literal_actual_finite_log_roster_and_its_original_adm_cut_and_local_inner_angle_spin_give_the_whole_original_spin_and_uncut_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
