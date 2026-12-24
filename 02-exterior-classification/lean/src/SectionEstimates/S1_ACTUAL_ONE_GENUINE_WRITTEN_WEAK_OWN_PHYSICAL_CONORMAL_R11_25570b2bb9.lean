import TOD4_TOD5_S1_ACTUAL_EACH_ACTIVE_TRUE_ENDPOINT_PAYS_ITS_OWN_AE_CONORMAL_FROM_OPEN_ORIGINAL_LABEL_BUFFER_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
import TOD4_TOD5_S1_ACTUAL_EACH_STRICTLY_INTERIOR_POINT_OF_THE_SAME_WRITTEN_WEAK_GRAPH_OWNS_ITS_ORIGINAL_OLD_CUT_JET
import TOD4_TOD5_S1_ACTUAL_TWO_SMOOTH_ENDPOINTS_AND_THE_TRUE_INTERIOR_CUT_PRICE_CONTROL_ITS_ORIGINAL_CLOSED_WEAK_HEIGHT_R8
import TOD4_TOD5_S1_ACTUAL_THE_SAME_CLOSED_WEAK_CUT_ROOM_PAYS_ITS_REAL_SMOOTHING_METRIC_ON_EVERY_INNER_COMPACT_CONVEX_BUFFER_R7
import TOD4_TOD5_S1_ACTUAL_THE_COMPACT_NATIVE_ROOM_PAYS_A_SINGLE_SLOPE_BOUND_FOR_EVERY_TRUE_WEAK_OR_STRICT_GRAPH_TANGENT_R14
import TOD4_TOD5_S1_ACTUAL_AE_FULL_TRUE_WEAK_CONORMAL_IS_FUTURE_NONNEGATIVE_BY_RADEMACHER_AND_ITS_ACTIVE_ENDPOINT_JET_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 8900000 in
/-- The original native weak room itself gives a smaller
closed-Lipschitz height. The slope price comes from the true
compact original metric tube, applied to the old cut wherever
that cut is active. Both real endpoint functions are already
smooth in this very chart. Where a given endpoint is active,
its own true weak conormal is gets its weak conormal from the very same original labelled physical face. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_original_native_height_has_its_local_closed_Lipschitz_and_ae_weak_conormal_without_preassigning_any_horizon_jet
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (Inv : ∀ z∈W.J×ˢN.Z,ContDiffAt ℝ ∞ N.F.symm (N.F z))
    (B' : Set X) (B'O : IsOpen B') (πC : Continuous π) (vis : ∀ q∈E,π q∈H.outside)
    (exactCopy : ∀ q∈B'∩closure E,π q∈H.outside→q∈E)
    (x₀ : SpaceModel) (Z₀ : x₀∈N.Z) (gap₀ : N.lo x₀≤N.hi x₀)
    (retained : (W.γ (e.symm x₀)).val∈B') :
    let u := W.h∘e.symm
    let Q := N.Z∩{x|N.lo x<N.hi x}
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    let future := fun (x : SpaceModel) (s : ℝ) (v : ℝ×SpaceModel)=>g (s,x) v v≤0∧g (s,x) v (1,0)<0
    ∃ a>0,ball x₀ a⊆N.Z ∧ ∃ L : NNReal,
      LipschitzOnWith L u (ball x₀ a∩{x|N.lo x≤N.hi x}) ∧
      ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball x₀ a∩Q),
        DifferentiableAt ℝ u x∧∀ v,future x (u x) v→0≤v.1-fderiv ℝ u x v.2 := by
  intro u Q g future
  let C := N.Z∩{x|N.lo x≤N.hi x}
  obtain ⟨Qo,UC,_,Hbounds,Rooms⟩ := N.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
  obtain ⟨a,a₀,b,b₀,aZ,bN,area⟩ := Rooms x₀ ⟨Z₀,gap₀⟩
  let K := closedBall (u x₀,x₀) b
  have Kc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨⟨G,gL⟩,_,timelike,orient⟩ :=
    actualS1_same_closed_weak_physical_room_supplies_its_smoothing_metric_on_each_inner_compact_buffer
      H π V U φ r A τ E P T D e W N Inv K Kc (convex_closedBall _ _) bN
  have bounds (x : SpaceModel) (X : x∈ball x₀ a∩{y|N.lo y≤N.hi y}) :
      (u x,x)∈K := area x ⟨X.1,aZ X.1,X.2⟩

  have sym (q : ℝ×SpaceModel) (Q : q∈K) (l j : ℝ×SpaceModel) : g q l j=g q j l := by
    let U₀ := (extChartAt STModel N.m).target
    let G₀ := coordTensor H.g N.m
    let V₀ := writtenTime H.timeDirection N.m
    have C₀ : ChartCone G₀ U₀ V₀ := actualChartCone H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction N.m Subset.rfl
    have QF : N.F q∈U₀ := by
      rw [(N.native q (bN Q)).2.2.1]
      exact (extChartAt STModel N.m).map_source (N.native q (bN Q)).2.2.2.1
    exact (C₀.metric _ QF).2.2 _ _
  obtain ⟨B,B₀,slope⟩ := actualS1_the_same_compact_physical_room_puts_one_slope_price_from_its_true_unit_form_evaluations
    K Kc g gL.continuousOn (fun q Q=>(timelike q (bN Q)).1) sym
  let L : NNReal := ⟨B,B₀⟩
  have old (x : SpaceModel) (X : x∈ball x₀ a) (lo : N.lo x<u x) (hi : u x<N.hi x) :
      DifferentiableAt ℝ u x∧‖fderiv ℝ u x‖≤(L:ℝ) := by
    obtain ⟨S,_,KQ⟩ := N.actual_same_strict_interior_weak_height_owns_the_old_cut_smooth_jet_and_physical_conormal x (aZ X) lo hi
    have XY : (u x,x)∈K := bounds x ⟨X,(lo.trans hi).le⟩
    exact ⟨S.differentiableAt (by simp),slope _ XY (fderiv ℝ u x) KQ⟩
  have visible : 0≤(N.hi-N.lo) x₀ := sub_nonneg.mpr gap₀
  have regular : (N.hi-N.lo) x₀=0→fderiv ℝ (N.hi-N.lo) x₀≠0 := by
    intro E
    rcases N.shape with A|A
    · exact False.elim ((sub_pos.mpr (A x₀ Z₀)).ne' E)
    · exact A x₀ Z₀
  obtain ⟨a',a'₀,a'A,L',Lip⟩ :=
    actualS1_same_true_endpoint_and_interior_prices_give_lipschitz_on_the_closed_visible_height_near_every_real_contact
      (ball x₀ a) isOpen_ball N.lo N.hi u x₀ (mem_ball_self a₀)
      (N.lo_smooth.mono aZ) (N.hi_smooth.mono aZ) visible regular
      (UC.mono (fun _ X=>⟨aZ X.1,X.2⟩))
      (fun x X E=>Hbounds x ⟨aZ X,E.le⟩) L old
  have closedRead (x : SpaceModel) (X : x∈C) : e.symm x∈closure D∩W.O := by
    have XO : e.symm x∈W.O := by rw [N.Oread]; exact ⟨x,X.1,rfl⟩
    refine ⟨(N.visible _ XO).2.mpr ?_,XO⟩
    rw [e.right_inv (N.ZE X.1)]
    exact X.2
  let χ := fun x=>(W.γ (e.symm x)).val
  have χC : ContinuousOn χ C :=
    continuous_subtype_val.continuousOn.comp
      (W.γC.comp (e.continuousOn_symm.mono (fun _ Y=>N.ZE Y.1)) closedRead)
      (fun _ _=>mem_univ _)
  have near : ∀ᶠ x in 𝓝 x₀,x∈C→χ x∈B' :=
    eventually_nhdsWithin_iff.mp ((χC x₀ ⟨Z₀,gap₀⟩).tendsto (B'O.mem_nhds retained))
  obtain ⟨δ,δ₀,small⟩ := Metric.mem_nhds_iff.mp near
  let b' := min a' δ
  have b'₀ : 0<b' := lt_min a'₀ δ₀
  have toA : ball x₀ b'⊆ball x₀ a' := ball_subset_ball (min_le_left _ _)
  have b'Z : ball x₀ b'⊆N.Z := toA.trans (a'A.trans aZ)
  have price (x : SpaceModel) (Y : x∈ball x₀ b'∩Q) : χ x∈B' := by
    apply small (ball_subset_ball (min_le_right _ _) Y.1)
    exact ⟨Y.2.1,(show N.lo x<N.hi x from Y.2.2).le⟩
  have Bo : IsOpen (ball x₀ b'∩Q) := isOpen_ball.inter Qo
  have Lip' : LipschitzOnWith L' u (ball x₀ b'∩Q) := Lip.mono (fun y Y=>⟨toA Y.1,(show N.lo y<N.hi y from Y.2.2).le⟩)
  have loD (x : SpaceModel) (X : x∈ball x₀ b'∩Q) : DifferentiableAt ℝ N.lo x :=
    ((N.lo_smooth.contDiffAt (N.Zo.mem_nhds X.2.1)).differentiableAt (by simp))
  have hiD (x : SpaceModel) (X : x∈ball x₀ b'∩Q) : DifferentiableAt ℝ N.hi x :=
    ((N.hi_smooth.contDiffAt (N.Zo.mem_nhds X.2.1)).differentiableAt (by simp))
  refine ⟨b',b'₀,b'Z,L',Lip.mono (fun _ Y=>⟨toA Y.1,Y.2⟩),?_⟩
  apply actualS1_original_weak_height_has_ae_nonnegative_conormal_using_only_the_endpoint_that_is_actually_active
    (volume : Measure SpaceModel) (ball x₀ b'∩Q) Bo N.lo u N.hi loD hiD Lip'
    (fun x X=>Hbounds x ⟨X.2.1,(show N.lo x<N.hi x from X.2.2).le⟩) future
    (fun x Y Ht v Fv=>N.actual_own_active_true_horizon_supplies_its_weak_product_conormal
      Inv B' B'O πC vis exactCopy x Y.2.1 Y.2.2 (price x Y) N.lo N.lo_smooth (Or.inl rfl) Ht v Fv.1 Fv.2)
    (fun x Y Ht v Fv=>N.actual_own_active_true_horizon_supplies_its_weak_product_conormal
      Inv B' B'O πC vis exactCopy x Y.2.1 Y.2.2 (price x Y) N.hi N.hi_smooth (Or.inr rfl) Ht v Fv.1 Fv.2)
  intro x X lx hx v Fv
  obtain ⟨_,check,_⟩ := N.actual_same_strict_interior_weak_height_owns_the_old_cut_smooth_jet_and_physical_conormal x X.2.1 lx hx
  have VX : (u x,x)∈W.J×ˢN.Z := bN (bounds x ⟨a'A (toA X.1),(show N.lo x<N.hi x from X.2.2).le⟩)
  have v0 : v≠0 := by
    intro E
    have J := Fv.2
    simp only [E,map_zero,zero_apply] at J
    exact (lt_irrefl (0:ℝ)) J
  exact check v ((orient _ VX v v0).mp Fv)

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_original_native_height_has_its_local_closed_Lipschitz_and_ae_weak_conormal_without_preassigning_any_horizon_jet
