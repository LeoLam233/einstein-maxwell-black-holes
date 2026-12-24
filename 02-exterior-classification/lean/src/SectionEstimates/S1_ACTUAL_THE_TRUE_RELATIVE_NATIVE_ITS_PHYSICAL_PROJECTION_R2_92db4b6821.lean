import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6800000 in
/-- The whole relative physical time band over the genuine closed
screen stays on its *actual* labelled short arcs. Its continuity is
that of the same first-clock flow and its original contact section.
Thus changing to a second-clock chart may be restricted on the label
space, rather than falsely stitching copies with equal projections. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_native_relative_band_across_its_own_closed_visible_screen_has_continuous_exact_labels
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W) :
    let C := N.Z∩{y|N.lo y≤N.hi y}
    let s := W.h∘e.symm
    let j := fun q : (ℝ×SpaceModel)=>W.f q.1 (e.symm q.2)
    ContinuousOn j (W.J×ˢC) ∧
      ∀ q∈W.J×ˢC,|q.1-s q.2|<r ∧
        j q=φ (q.1-s q.2,(W.γ (e.symm q.2)).val) := by
  intro C s j
  let K := W.J×ˢC
  have read (y : SpaceModel) (Y : y∈C) : e.symm y∈closure D∩W.O := by
    have Q : e.symm y∈W.O := by rw [N.Oread]; exact ⟨y,Y.1,rfl⟩
    refine ⟨(N.visible _ Q).2.mpr ?_,Q⟩
    rw [e.right_inv (N.ZE Y.1)]
    exact Y.2
  have facts (q : (ℝ×SpaceModel)) (Q : q∈K) :
      |q.1-s q.2|<r ∧ j q=φ (q.1-s q.2,(W.γ (e.symm q.2)).val) := by
    let y := e.symm q.2
    have Y := read q.2 Q.2
    have J : s q.2∈W.J := N.heightInClock _ Y
    have t := W.motion y Y.2 q.1 Q.1
    have u := W.motion y Y.2 (s q.2) J
    obtain ⟨aU,_⟩ := W.repr y Y.2
    have contact : (W.γ y).val=W.f (s q.2) y := (W.contact _ Y).1
    have ret : φ (-(s q.2-W.a),(W.γ y).val)=W.f W.a y := by
      rw [contact]
      exact A.reverse _ aU _ u.1 _ u.2.2.1 u.2.2.2
    have n : -(s q.2-W.a)∈Icc (-r) r :=
      ⟨by linarith only [u.2.2.1.2],by linarith only [u.2.2.1.1]⟩
    have line := A.compose _ (W.γ y).property _ aU _ t.1 _ n _ t.2.2.1 ret t.2.2.2
    have addr : -(s q.2-W.a)+(q.1-W.a)=q.1-s q.2 := by ring
    rw [addr] at line
    have big : q.1-s q.2∈Icc (-(2*r)) (2*r) :=
      ⟨by linarith only [t.2.2.1.1,u.2.2.1.2],by linarith only [t.2.2.1.2,u.2.2.1.1]⟩
    exact ⟨A.nonreturn _ (W.γ y).property _ t.1 _ big line,line.symm⟩
  refine ⟨?_,facts⟩
  let delta (q : K) : ℝ := q.val.1-s q.val.2
  let b (q : K) : U := W.γ (e.symm q.val.2)
  have sp : ContinuousOn s C :=
    (N.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product).2.1
  have bc : ContinuousOn (fun y : SpaceModel=>W.γ (e.symm y)) C :=
    W.γC.comp (e.continuousOn_symm.mono (fun _ Y=>N.ZE Y.1)) read
  have tC : Continuous (fun q : K=>q.val.1) := continuous_fst.comp continuous_subtype_val
  have yC : Continuous (fun q : K=>q.val.2) := continuous_snd.comp continuous_subtype_val
  have deltaC : Continuous delta := tC.sub (sp.comp_continuous yC fun q=>q.property.2)
  have bC : Continuous b := bc.comp_continuous yC fun q=>q.property.2
  let d (q : K) : Icc (-r) r := ⟨delta q,⟨(abs_lt.mp (facts q.val q.property).1).1.le,
    (abs_lt.mp (facts q.val q.property).1).2.le⟩⟩
  have dC : Continuous d := deltaC.subtype_mk _
  have whole := A.joint.comp (dC.prodMk bC)
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert whole using 1
  funext q
  exact (facts q.val q.property).2

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_native_relative_band_across_its_own_closed_visible_screen_has_continuous_exact_labels
