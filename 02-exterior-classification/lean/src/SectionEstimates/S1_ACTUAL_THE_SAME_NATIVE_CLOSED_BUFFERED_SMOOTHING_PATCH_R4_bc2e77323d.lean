import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
import TOD4_TOD5_S1_ACTUAL_THE_WRITTEN_WEAK_ROOM_PAYS_ITS_OWN_INWARD_KERNEL_ON_ITS_ACTUAL_ORIGINAL_POSITIVE_GAP_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold ContDiff Topology
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6500000 in
/-- From the actual closed visible time graph, choose one
smaller closed target and a genuinely open source. The same
inward sampling in the original chart lies in that source,
not just somewhere in the larger physical coordinate room.
Its closure remains inside the same given Lipschitz and
metric working domain. This includes the natural edge. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_true_inward_samples_and_the_exact_closed_native_height_share_one_buffered_open_smoothing_patch
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (q : Quotient (actualS1ShortLocalFlowSetoid U φ r A)) (Q : q∈closure D∩W.O)
    (a : ℝ) (a₀ : 0<a) (room : ball (e q) a⊆N.Z) :
    let C := {x|N.lo x≤N.hi x}
    let B := N.Z∩{x|N.lo x<N.hi x}
    ∃ (d : SpaceModel) (s c ε₀ : ℝ),0<c∧c<s∧s<a∧0<ε₀∧
      let X := ball (e q) s∩B
      let K := closedBall (e q) c∩C
      IsOpen X ∧ K⊆closure X ∧ closure X⊆ball (e q) a∩C∧
      ∀ ε∈Ioo (0:ℝ) ε₀,∀ x∈K,∀ h : SpaceModel,‖h‖≤ε→x+ε•d-h∈X := by
  intro C B
  obtain ⟨BO,_,dense,_,_⟩ := N.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
  obtain ⟨d,b,k,b₀,k₀,bZ,sample⟩ := N.actual_true_selected_gap_chooses_one_inward_sampling_buffer_in_its_own_physical_room q Q
  let s := min (a/2) b
  let c := s/2
  have s₀ : 0<s := lt_min (half_pos a₀) b₀
  have sA : s<a := (min_le_left _ _).trans_lt (half_lt_self a₀)
  have cs : c<s := half_lt_self s₀
  let X := ball (e q) s∩B
  let K := closedBall (e q) c∩C
  have XO : IsOpen X := isOpen_ball.inter BO
  have KZ : K⊆N.Z := fun _ J=>room (mem_ball.mpr ((mem_closedBall.mp J.1).trans_lt (cs.trans sA)))
  have XS : X⊆closedBall (e q) s := fun _ Y=>ball_subset_closedBall Y.1
  have cS : closure X⊆closedBall (e q) s := closure_minimal XS isClosed_closedBall
  have La : closure X⊆ball (e q) a :=
    fun _ Y=>mem_ball.mpr ((mem_closedBall.mp (cS Y)).trans_lt sA)
  have XC (x : SpaceModel) (Y : x∈closure X) : x∈C := by
    have Z := room (La Y)
    let _ : (𝓝[X] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp Y
    have l : Tendsto N.lo (𝓝[X] x) (𝓝 (N.lo x)) :=
      ((N.lo_smooth.continuousOn x Z).continuousAt (N.Zo.mem_nhds Z)).tendsto.mono_left nhdsWithin_le_nhds
    have h : Tendsto N.hi (𝓝[X] x) (𝓝 (N.hi x)) :=
      ((N.hi_smooth.continuousOn x Z).continuousAt (N.Zo.mem_nhds Z)).tendsto.mono_left nhdsWithin_le_nhds
    have Vx : ∀ᶠ y in 𝓝[X] x,y∈X := self_mem_nhdsWithin
    exact le_of_tendsto_of_tendsto l h
      (Vx.mono (fun y Y=>(show N.lo y<N.hi y from Y.2.2).le))
  have KD (x : SpaceModel) (Y : x∈K) : x∈closure X := by
    have YS := mem_ball.mpr ((mem_closedBall.mp Y.1).trans_lt cs)
    have YB : x∈closure B := dense ⟨KZ Y,Y.2⟩
    apply mem_closure_iff_nhds.mpr
    intro S SS
    obtain ⟨z,Z,W⟩ := mem_closure_iff_nhds.mp YB _
      (inter_mem SS (isOpen_ball.mem_nhds YS))
    exact ⟨z,Z.1,Z.2,W⟩
  let J := ‖d‖+1
  have J₀ : 0<J := by dsimp [J]; positivity
  let ε₀ := min k (c/J)
  have ep : 0<ε₀ := lt_min k₀ (div_pos (half_pos s₀) J₀)
  refine ⟨d,s,c,ε₀,half_pos s₀,cs,sA,ep,XO,KD,fun x Y=>⟨La Y,XC x Y⟩,?_⟩
  intro ε ee x xx h hh
  have xe : e.symm x∈closure D := by
    have OZ : e.symm x∈W.O := by rw [N.Oread]; exact ⟨x,KZ xx,rfl⟩
    apply (N.visible _ OZ).2.mpr
    rw [e.right_inv (N.ZE (KZ xx))]
    exact xx.2
  have ek : ε∈Ioo (0:ℝ) k := ⟨ee.1,ee.2.trans_le (min_le_left _ _)⟩
  have xx' : x∈closedBall (e q) b :=
    closedBall_subset_closedBall (cs.le.trans (min_le_right _ _)) xx.1
  have A' := (sample ε ek x xx' xe).self_of_nhds h hh
  let y := x+ε•d-h
  have yy : y∈B := by
    have H' := (N.visible (e.symm y) A'.2.1.2).1.mp A'.2.1.1
    rw [e.right_inv (N.ZE A'.1)] at H'
    exact ⟨A'.1,H'⟩
  have R : ε*J<c := (lt_div_iff₀ J₀).mp (ee.2.trans_le (min_le_right _ _))
  have norm : ‖ε • d-h‖≤ε*J := by
    calc
      _≤‖ε • d‖+‖h‖ := norm_sub_le _ _
      _≤ε*‖d‖+ε := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ee.1]; exact add_le_add_right hh _
      _=_ := by dsimp [J]; ring
  have move : dist y x=‖ε • d-h‖ := by
    rw [dist_eq_norm]
    congr 1
    dsimp [y]
    abel
  have Xy : y∈ball (e q) s := by
    apply mem_ball.mpr
    calc
      dist y (e q) ≤ dist y x+dist x (e q) := dist_triangle _ _ _
      _ ≤ ε*J+c := by rw [move]; exact add_le_add norm (mem_closedBall.mp xx.1)
      _ < s := by dsimp only [c] at R ⊢; linarith only [R]
  exact ⟨Xy,yy⟩

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_true_inward_samples_and_the_exact_closed_native_height_share_one_buffered_open_smoothing_patch
