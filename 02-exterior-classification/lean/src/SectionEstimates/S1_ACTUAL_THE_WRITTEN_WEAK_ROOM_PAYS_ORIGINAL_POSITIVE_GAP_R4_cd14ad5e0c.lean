import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8
import TOD4_TOD5_S1_ACTUAL_TRUE_REGULAR_VISIBLE_GAP_PAYS_ITS_OWN_INWARD_SAMPLING_ON_THE_UNCHANGED_NATIVE_SCREEN_R3

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3300000 in
/-- In the physical smoothing room selected by the raw compact
graph, the actual signed gap chooses all future inward convolution
samples. The samples stay on the very same open visible quotient;
there are genuine product points at the corresponding true
clock heights, including for test points on the closed edge. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_true_selected_gap_chooses_one_inward_sampling_buffer_in_its_own_physical_room
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (p : M)→TVec p}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    {τ : X→ℝ} {E Past Fut : Set X}
    {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D Past Fut E}
    (B : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E Past Fut D e W)
    (y : Quotient (actualS1ShortLocalFlowSetoid U φ r A)) (Y : y∈closure D∩W.O) :
    ∃ (d : SpaceModel) (b ε₀ : ℝ),0<b∧0<ε₀∧closedBall (e y) b⊆B.Z∧
      ∀ ε∈Ioo (0:ℝ) ε₀,∀ x∈closedBall (e y) b,e.symm x∈closure D→
        ∀ᶠ q in 𝓝 x,∀ k : SpaceModel,‖k‖≤ε→
          let z := q+ε•d-k
          let z' := e.symm z
          z∈B.Z∧z'∈D∩W.O∧
          W.h z'∈Icc (B.lo z) (B.hi z)∧
          (W.h z',z)∈B.F.source∧B.F (W.h z',z)=(extChartAt STModel B.m) (π (W.γ z').val) := by
  have center : e y∈B.Z := by
    have H : y∈e.symm '' B.Z := B.Oread ▸ Y.2
    obtain ⟨q,Q,hq⟩ := H
    rw [←hq,e.right_inv (B.ZE Q)]
    exact Q
  have read (x : SpaceModel) (X : x∈B.Z) : e.symm x∈W.O∧e (e.symm x)=x := by
    refine ⟨?_,e.right_inv (B.ZE X)⟩
    rw [B.Oread]
    exact ⟨x,X,rfl⟩
  let h := B.hi-B.lo
  have sy : ContDiffAt ℝ 1 h (e y) :=
    ((B.hi_smooth.sub B.lo_smooth).contDiffAt (B.Zo.mem_nhds center)).of_le (by simp)
  have hy : 0≤h (e y) := sub_nonneg.mpr ((B.visible y Y.2).2.mp Y.1)
  have simple (H : h (e y)=0) : fderiv ℝ h (e y)≠0 := by
    rcases B.shape with full|simple
    · exact ((sub_pos.mpr (full _ center)).ne' H).elim
    · exact simple _ center
  obtain ⟨d,b,ε₀,b₀,eps,BZ,pay⟩ :=
    actualS1_true_regular_signed_gap_pays_a_uniform_native_inward_kernel_with_open_sampling_buffer B.Z B.Zo h
      (e y) center sy hy simple
  refine ⟨d,b,ε₀,b₀,eps,BZ,?_⟩
  intro ε eps' x X XC
  have xZ := BZ X
  obtain ⟨xO,xI⟩ := read x xZ
  have hx : 0≤h x := by
    have I := (B.visible (e.symm x) xO).2.mp XC
    rw [xI] at I
    exact sub_nonneg.mpr I
  filter_upwards [pay ε eps' x X hx] with q Q
  intro k K z z'
  have Z : z∈B.Z := (Q k K).1
  obtain ⟨zO,zI⟩ := read z Z
  have zD : z'∈D := by
    apply (B.visible z' zO).1.mpr
    change e z'=z at zI
    rw [zI]
    exact sub_pos.mp (Q k K).2
  have zz : z'∈closure D∩W.O := ⟨subset_closure zD,zO⟩
  have G := W.positive z' ⟨zD,zO⟩
  obtain ⟨L,H⟩ := B.ends z'
  change e z'=z at zI
  rw [zI] at L H
  have range : W.h z'∈Icc (B.lo z) (B.hi z) := by simpa only [L,H] using G.2.2.1
  have nat := B.native (W.h z',z) ⟨B.heightInClock z' zz,Z⟩
  have physical : B.F (W.h z',z)=(extChartAt STModel B.m) (π (W.f (W.h z') z')) := nat.2.2.1
  rw [←(W.contact z' zz).1] at physical
  exact ⟨Z,⟨zD,zO⟩,range,nat.1,physical⟩

end
end EMClassification
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_true_selected_gap_chooses_one_inward_sampling_buffer_in_its_own_physical_room
