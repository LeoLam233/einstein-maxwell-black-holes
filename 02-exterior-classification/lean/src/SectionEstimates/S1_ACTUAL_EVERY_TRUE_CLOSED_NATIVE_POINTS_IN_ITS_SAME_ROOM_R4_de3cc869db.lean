import TOD4_TOD5_S1_ACTUAL_THE_TRUE_RELATIVE_NATIVE_BAND_MOVES_THE_EXACT_CONTACT_LABEL_CONTINUOUSLY_NOT_JUST_ITS_PHYSICAL_PROJECTION_R2
import TOD4_TOD5_S1_ACTUAL_EACH_STRICTLY_INTERIOR_POINT_OF_THE_SAME_WRITTEN_WEAK_GRAPH_OWNS_ITS_ORIGINAL_OLD_CUT_JET
namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 10000000 in
/-- A true Γ contact is a limit of copied DOC points in its
own native product, even at a collapsed gap. Approach by
positive-gap transverse coordinates, then approach the old
height inside each open vertical interval. As a result the
genuine separated contact, not just its physical projection,
is in the original copied DOC closure. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_same_closed_height_is_in_the_closure_of_its_unchanged_copied_exterior
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (x : SpaceModel) (XZ : x∈N.Z) (XG : N.lo x≤N.hi x) :
    (W.γ (e.symm x)).val∈closure E := by
  let C := N.Z∩{y|N.lo y≤N.hi y}
  let B := N.Z∩{y|N.lo y<N.hi y}
  let u := W.h∘e.symm
  let j := fun p : ℝ×SpaceModel=>W.f p.1 (e.symm p.2)
  let G := {p : ℝ×SpaceModel|p.1∈W.J∧p.2∈B∧p.1∈Ioo (N.lo p.2) (N.hi p.2)}
  obtain ⟨_,uC,dense,bounds,_⟩ := N.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
  have BC : B⊆C := fun _ Y=>⟨Y.1,(show N.lo _<N.hi _ from Y.2).le⟩
  have read (y : SpaceModel) (Y : y∈C) : e.symm y∈closure D∩W.O := by
    have Q : e.symm y∈W.O := by rw [N.Oread]; exact ⟨y,Y.1,rfl⟩
    refine ⟨(N.visible _ Q).2.mpr ?_,Q⟩
    rw [e.right_inv (N.ZE Y.1)]
    exact Y.2
  have CX : x∈C := ⟨XZ,XG⟩
  have px : (u x,x)∈W.J×ˢC := ⟨N.heightInClock _ (read x CX),CX⟩
  have sub : G⊆W.J×ˢC := fun _ P=>⟨P.1,BC P.2.1⟩
  have jE : MapsTo j G E := by
    intro p P
    have Q := (read p.2 (BC P.2.1)).2
    have Z : e.symm p.2∈D := by
      apply (N.visible _ Q).1.mpr
      rw [e.right_inv (N.ZE P.2.1.1)]
      exact P.2.1.2
    have J := (W.positive _ ⟨Z,Q⟩).2.1 p.1 P.1
    rcases N.ends (e.symm p.2) with ⟨lo,hi⟩
    rw [e.right_inv (N.ZE P.2.1.1)] at lo hi
    rw [lo,hi] at J
    exact J.mp P.2.2
  have gx : (u x,x)∈closure G := by
    apply mem_closure_iff_nhds.mpr
    intro O OO
    obtain ⟨d,d₀,dO⟩ := Metric.mem_nhds_iff.mp OO
    have J : ∀ᶠ y in 𝓝[C] x,(u y,y)∈ball (u x,x) (d/2)∧u y∈W.J := by
      have h := (uC x CX).prodMk continuousAt_id.continuousWithinAt
      exact (h.tendsto.eventually (ball_mem_nhds (u x,x) (half_pos d₀))).and
        ((uC x CX).tendsto.eventually (W.Jo.eventually_mem px.1))
    have G' : ∀ᶠ y in 𝓝 x,y∈C→(u y,y)∈ball (u x,x) (d/2)∧u y∈W.J :=
      eventually_nhdsWithin_iff.mp J
    obtain ⟨y,yG,yB⟩ := mem_closure_iff_nhds.mp (dense CX) _ G'
    have yA := yG (BC yB)
    have endB : u y∈closure (Ioo (N.lo y) (N.hi y)) := by
      rw [closure_Ioo (show N.lo y<N.hi y from yB.2).ne]
      exact bounds y (BC yB)
    obtain ⟨t,tOK,tG⟩ := mem_closure_iff_nhds.mp endB _ (inter_mem
      (ball_mem_nhds (u y) (half_pos d₀)) (W.Jo.mem_nhds yA.2))
    have b₁ : dist (t,y) (u y,y)<d/2 := by
      change max (dist t (u y)) (dist y y)<d/2
      rw [dist_self]
      exact max_lt_iff.mpr ⟨mem_ball.mp tOK.1,half_pos d₀⟩
    have b₂ : dist (u y,y) (u x,x)<d/2 := mem_ball.mp yA.1
    exact ⟨(t,y),dO (mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith only [b₁,b₂]))),tOK.2,yB,tG⟩
  let _ : (𝓝[G] (u x,x)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp gx
  have jc := N.actual_native_relative_band_across_its_own_closed_visible_screen_has_continuous_exact_labels
  have J := ((jc.1 (u x,x) px).mono sub).tendsto
  have EA : ∀ᶠ p in 𝓝[G] (u x,x),j p∈closure E :=
    Filter.mem_of_superset (self_mem_nhdsWithin : G∈𝓝[G] (u x,x)) (fun p P=>subset_closure (jE P))
  have closed := isClosed_closure.mem_of_tendsto J EA
  rw [(W.contact _ (read x CX)).1]
  exact closed

set_option maxHeartbeats 7500000 in
/-- On the usual old physical exterior annulus the exact
buffer identifies the existing graph, rather than placing
a second graph nearby. The existing closed weak sheet is
therefore strictly interior to both of its physical caps,
is smooth at its own height, and already has the strict
conormal of the old spacelike cut. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_a_closed_contact_over_an_original_visible_buffer_point_is_the_true_smooth_old_section
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (B : Set X) (exactCopy : ∀ z∈B∩closure E,π z∈H.outside→z∈E)
    (DP : D=Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A) '' (Subtype.val ⁻¹' E))
    (x : SpaceModel) (XZ : x∈N.Z) (XG : N.lo x≤N.hi x)
    (Xb : (W.γ (e.symm x)).val∈B) (Xp : π (W.γ (e.symm x)).val∈H.outside) :
    let u := W.h∘e.symm
    let z := N.F (u x,x)
    let J := fderiv ℝ N.F (u x,x)
    N.lo x<u x∧u x<N.hi x∧ContDiffAt ℝ ∞ u x ∧
      ∀ v,ChartCausal (coordTensor H.g N.m) (writtenTime H.timeDirection N.m) z (J v)→
        0<v.1-fderiv ℝ u x v.2 := by
  intro u z J
  let y := e.symm x
  have Y : y∈W.O := by rw [N.Oread]; exact ⟨x,XZ,rfl⟩
  have read : e y=x := e.right_inv (N.ZE XZ)
  have YC : y∈closure D := (N.visible _ Y).2.mpr (read.symm ▸ XG)
  have GE : (W.γ y).val∈E :=
    exactCopy _ ⟨Xb,N.actual_same_closed_height_is_in_the_closure_of_its_unchanged_copied_exterior x XZ XG⟩ Xp
  have YD : y∈D := by
    rw [DP]
    exact ⟨W.γ y,GE,(W.contact _ ⟨YC,Y⟩).2⟩
  have J' : u x∈W.J := N.heightInClock y ⟨YC,Y⟩
  have F : W.f (u x) y∈E := (W.contact _ ⟨YC,Y⟩).1 ▸ GE
  have b := ((W.positive _ ⟨YD,Y⟩).2.1 (u x) J').mpr F
  obtain ⟨l,h⟩ := N.ends y
  rw [l,h,read] at b
  obtain ⟨smooth,strict,_⟩ :=
    N.actual_same_strict_interior_weak_height_owns_the_old_cut_smooth_jet_and_physical_conormal x XZ b.1 b.2
  exact ⟨b.1,b.2,smooth,strict⟩

end
end EMClassification
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_closed_height_is_in_the_closure_of_its_unchanged_copied_exterior
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_a_closed_contact_over_an_original_visible_buffer_point_is_the_true_smooth_old_section
