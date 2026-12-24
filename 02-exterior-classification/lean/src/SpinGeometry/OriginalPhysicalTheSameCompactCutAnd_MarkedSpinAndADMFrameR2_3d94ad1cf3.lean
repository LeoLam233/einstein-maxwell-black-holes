import C30RSeatSpin.OriginalPhysicalTheSameDistinctAngularCutAndItsActualBoundaryFramesProduceOneOriginalSpinLiftAndUncutADMFrame
import C30RSeatSpin.OriginalPhysicalTheSameLocalBoundarySpinCocycleErasesTheNativeSingularObstructionOnItsOwnActualCompactCutBoundaryR2

/-! Consume the actual local boundary Spin cocycle directly. No
trivialization of that boundary bundle is required. The same compact
cut's boundary generator theorem and the actual collar deformation
then pay the obstruction on the full original uncut atlas and its
genuine ADM chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {X ι I : Type*} {Y : ι→Type*}
  [TopologicalSpace X] [∀i,TopologicalSpace (Y i)]
  [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
  {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}

theorem the_same_actual_compact_cut_and_its_local_boundary_spin_comparisons_supply_the_whole_original_atlas_and_true_uncut_ADM_frame
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : ι→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset ι)
    (compact : IsCompact (originalDistinctAngularEndCut C b J))
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀j k,A.metric p y j k=A.metric p y k j)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : X) :
    let K := originalDistinctAngularEndCut C b J
    let B := actualDistinctOriginalCutBoundary C b J
    let f : C(B,X) := ⟨fun x=>x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
    ActualOriginalLocalBoundarySpinFrames A o f I →
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  classical
  intro K B f localFrames
  have hc := (every_actual_distinct_old_angular_boundary_class_generates_the_absolute_second_class_of_the_same_compact_cut_before_any_sphere_replacement
    C b hb sep J compact).2
  let inc : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(B,K) := ⟨Subtype.val,continuous_subtype_val⟩
  have fj : inc.comp j=f := by apply ContinuousMap.ext; intro x; rfl
  obtain ⟨P⟩ := actual_original_complete_physical_atlas_supplies_its_genuine_singular_edge_and_triangle_choices
    (A:=A) (o:=o) unit sym pos diff
  let q := P.originalSingularSpinObstruction
  have closed (z : NativeChain X 3) : q (nativeDel3 X z)=0 :=
    P.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra unit sym pos diff z
  have bd (v : NativeChain B 2) (vc : nativeDel2 B v=0) :
      q (nativeChainPush f 2 v)=0 :=
    localFrames.the_actual_local_boundary_spin_frames_kill_the_same_native_singular_obstruction_on_every_original_boundary_two_cycle
      P unit sym pos diff v vc
  let qK := q.comp (nativeChainPush inc 2)
  have vanish : (nativeDel2 K).ker≤qK.ker := by
    intro z hz
    change nativeDel2 K z=0 at hz
    change qK z=0
    obtain ⟨v,w,vc,eq⟩ := hc z hz
    rw [eq,map_add]
    have e₁ : qK (nativeSubspacePush B 2 v)=0 := by
      change q (nativeChainPush inc 2 (nativeChainPush j 2 v))=0
      have h := LinearMap.congr_fun
        (actual_native_singular_chain_push_preserves_the_identical_continuous_composition inc j 2) v
      change nativeChainPush (inc.comp j) 2 v=nativeChainPush inc 2 (nativeChainPush j 2 v) at h
      rw [←h,fj]
      exact bd v vc
    have e₂ : qK (nativeDel3 K w)=0 := by
      change q (nativeChainPush inc 2 (nativeDel3 K w))=0
      rw [←nativeDel3_push]
      exact closed _
    rw [e₁,e₂,add_zero]
  obtain ⟨aK,hK⟩ := EMClassification.Tod3.SpinObstructionPoly.linear_functional_coboundary_of_kills_cycles
    (nativeDel2 K) qK vanish
  obtain ⟨r,_,H,_⟩ := the_same_original_heterogeneous_log_collars_strongly_deform_onto_their_literal_finite_cut C b hb sep J
  obtain ⟨aX,hX⟩ := a_closed_native_singular_two_cochain_extends_its_actual_coboundary_along_the_same_original_retract
    inc r H q closed aK hK
  obtain ⟨S,read⟩ := the_actual_original_singular_spin_primitive_gives_one_smooth_marked_lift_of_the_entire_original_physical_frame_atlas
    P aX hX connected unit sym pos diff
  exact ⟨S,read,the_same_smooth_marked_spin_lift_has_its_whole_original_uncut_ADM_frame_with_no_overlap_connectedness_premise
    S ADMpoint read unit sym pos⟩

#print axioms the_same_actual_compact_cut_and_its_local_boundary_spin_comparisons_supply_the_whole_original_atlas_and_true_uncut_ADM_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
