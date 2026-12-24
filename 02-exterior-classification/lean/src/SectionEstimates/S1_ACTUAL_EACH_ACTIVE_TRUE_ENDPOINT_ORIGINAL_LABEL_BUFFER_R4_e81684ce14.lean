import TOD4_TOD5_S1_ACTUAL_THE_TRUE_ACTIVE_ENDPOINT_IN_ONE_ORIGINAL_OPEN_LABEL_BUFFER_IS_ITS_OWN_VISIBLE_HORIZON_R3
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NONLINEAR_ORIGINAL_HORIZON_FACE_HAS_NONNEGATIVE_FUTURE_CONORMAL_ON_ITS_OWN_PRODUCT_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_CLOSED_WEAK_CUT_ROOM_PAYS_ITS_REAL_SMOOTHING_METRIC_ON_EVERY_INNER_COMPACT_CONVEX_BUFFER_R7

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6300000 in
/-- Selecting either genuine cap at a positive-gap weak
contact propagates that cap, with the same label, through an
open physical graph germ. A smooth cap which misses the time
window is never used in this conclusion. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_own_active_true_horizon_supplies_its_weak_product_conormal
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (Inv : ∀ q∈W.J×ˢN.Z,ContDiffAt ℝ ∞ N.F.symm (N.F q))
    (B : Set X) (BO : IsOpen B) (πC : Continuous π)
    (vis : ∀ q∈E,π q∈H.outside)
    (exactCopy : ∀ q∈B∩closure E,π q∈H.outside→q∈E)
    (x : SpaceModel) (X : x∈N.Z) (gap : N.lo x<N.hi x)
    (contact : (W.γ (e.symm x)).val∈B)
    (b : SpaceModel→ℝ) (bS : ContDiffOn ℝ ∞ b N.Z)
    (kind : b=N.lo∨b=N.hi) (hit : W.h (e.symm x)=b x) :
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    ∀ v : ℝ×SpaceModel,g (b x,x) v v≤0→g (b x,x) v (1,0)<0→0≤v.1-fderiv ℝ b x v.2 := by
  intro g
  let Q := N.Z∩{y|N.lo y<N.hi y}
  obtain ⟨QO,_,_,_,_⟩ := N.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
  let O := Q∩b ⁻¹' W.J
  have OZ : O⊆N.Z := fun _ Y=>Y.1.1
  have OO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro y Y
    exact (QO.eventually_mem Y.1).and
      (((bS.continuousOn y (OZ Y)).continuousAt (N.Zo.mem_nhds (OZ Y))).tendsto (W.Jo.mem_nhds Y.2))
  have owns (y : SpaceModel) (Y : y∈Q) : e.symm y∈D∩W.O := by
    have W₂ : e.symm y∈W.O := by rw [N.Oread]; exact ⟨y,Y.1,rfl⟩
    refine ⟨(N.visible _ W₂).1.mpr ?_,W₂⟩
    rw [e.right_inv (N.ZE Y.1)]
    exact Y.2
  have xx : x∈Q := ⟨X,gap⟩
  have XC : e.symm x∈closure D∩W.O := ⟨subset_closure (owns x xx).1,(owns x xx).2⟩
  have xO : x∈O := ⟨xx,by
    change b x∈W.J
    rw [←hit]
    exact N.heightInClock _ XC⟩
  let K := e.symm '' O
  have KO : K⊆closure D∩W.O := by
    rintro _ ⟨y,Y,rfl⟩
    exact ⟨subset_closure (owns y Y.1).1,(owns y Y.1).2⟩
  have KZ : MapsTo e K N.Z := by
    rintro _ ⟨y,Y,rfl⟩
    rw [e.right_inv (N.ZE (OZ Y))]
    exact OZ Y
  have KS : K⊆e.source := by
    rintro _ ⟨y,Y,rfl⟩
    exact e.map_target (N.ZE (OZ Y))
  let cap := fun y=>W.f (b y) (e.symm y)
  have wC : ContinuousOn (fun y=>W.f ((b∘e) y) y) K :=
    W.actual_same_weak_centre_pushes_every_continuous_working_cap_into_its_original_labelled_copy
      K KO (b∘e) (bS.continuousOn.comp (e.continuousOn.mono KS) KZ)
      (fun y Y=>N.heightInClock y (KO Y))
      (by
        rintro _ ⟨y,Y,rfl⟩
        change b (e (e.symm y))∈W.J
        rw [e.right_inv (N.ZE (OZ Y))]
        exact Y.2)
  have capC : ContinuousOn cap O :=
    (wC.comp (e.continuousOn_symm.mono (fun _ Y=>N.ZE (OZ Y))) (fun y Y=>mem_image_of_mem _ Y)).congr
      (fun y Y=>congrArg (fun t=>W.f (b t) (e.symm y)) (e.right_inv (N.ZE (OZ Y))).symm)
  let Ω := O∩cap ⁻¹' B
  have ΩO : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    intro y Y
    exact (OO.eventually_mem Y.1).and ((capC.continuousAt (OO.mem_nhds Y.1)).tendsto (BO.mem_nhds Y.2))
  have Bx : cap x∈B := by
    change W.f (b x) (e.symm x)∈B
    rw [←hit,←(W.contact _ XC).1]
    exact contact
  have Xin : x∈Ω := ⟨xO,Bx⟩
  let Z := W.J×ˢN.Z
  have z (y : SpaceModel) (Y : y∈Ω) : (b y,y)∈Z := ⟨Y.1.2,OZ Y.1⟩
  let C := extChartAt STModel N.m
  have base (y : SpaceModel) (Y : y∈Ω) : C.symm (N.F (b y,y))=π (cap y) := by
    rw [(N.native _ (z y Y)).2.2.1,C.left_inv (N.native _ (z y Y)).2.2.2.1]
  have ft (y : SpaceModel) (Y : y∈Ω) : N.F (b y,y)∈C.target := by
    rw [(N.native _ (z y Y)).2.2.1]
    exact C.map_source (N.native _ (z y Y)).2.2.2.1
  have future : ChartTimelike (coordTensor H.g N.m) (writtenTime H.timeDirection N.m)
      (N.F (b x,x)) (fderiv ℝ N.F (b x,x) (1,0)) := by
    have B' := N.native _ (z x Xin)
    obtain ⟨a,ha,ta⟩ := B'.2.2.2.2
    have J : HasDerivAt (fun t : ℝ=>(t,x)) (1,0) (b x) :=
      (hasDerivAt_id (b x)).prodMk (hasDerivAt_const (b x) x)
    have D' := (B'.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (b x) J
    rw [D'.unique ha]
    exact ta
  have ach := actualS1_original_chronological_frontiers_are_achronal_in_the_true_metric H
  have labels (y : SpaceModel) (Y : y∈Ω) :=
    N.actual_own_active_cap_inside_the_true_buffer_is_on_its_signed_visible_horizon
      B πC vis exactCopy y (OZ Y.1) Y.1.1.2 (b y) Y.1.2 Y.2
  have common : ∃ A' : Set M,(∀ p∈A',∀ q∈A',¬Chronological H.g H.timeDirection p q)∧
      ∀ y∈Ω,C.symm (N.F (b y,y))∈A' := by
    rcases kind with k|k
    · refine ⟨H.HminusClosed,ach.1,?_⟩
      intro y Y
      rw [base y Y]
      exact ((labels y Y).1 (congrFun k y)).1
    · refine ⟨H.HplusClosed,ach.2,?_⟩
      intro y Y
      rw [base y Y]
      exact ((labels y Y).2 (congrFun k y)).1
  obtain ⟨A',HA,FA⟩ := common
  have good := H.actualS1_true_non_linear_native_face_in_one_original_achronal_sheet_has_its_own_weak_future_conormal
    N.m N.F Ω ΩO b (bS.mono (fun _ Y=>OZ Y.1)) (fun y Y=>(N.native _ (z y Y)).2.1)
    ft A' HA FA x Xin future
  obtain ⟨_,_,_,orient⟩ :=
    actualS1_same_closed_weak_physical_room_supplies_its_smoothing_metric_on_each_inner_compact_buffer
      H π V U φ r A τ E P T D e W N Inv ∅ isCompact_empty (by intro u U; exact False.elim U) (empty_subset _)
  intro v Mv Tv
  have vn : v≠0 := by
    intro Q
    have F : g (b x,x) (0:ℝ×SpaceModel) (1,0)<0 := Q ▸ Tv
    simp at F
  exact good.2 v ((orient _ (z x Xin) v vn).mp ⟨Mv,Tv⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_own_active_true_horizon_supplies_its_weak_product_conormal
