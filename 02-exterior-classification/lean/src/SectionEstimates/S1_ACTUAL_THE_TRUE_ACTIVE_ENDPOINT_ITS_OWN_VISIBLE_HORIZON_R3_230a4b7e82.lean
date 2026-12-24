import TOD4_TOD5_S1_ACTUAL_EVERY_TRUE_SHORT_NONLINEAR_WRITTEN_VERTICAL_SEGMENT_READS_THE_SAME_ORIGINAL_TIMELIKE_PIECE_R3
import TOD4_TOD5_S1_ACTUAL_A_GENUINE_ACTIVE_END_OF_THE_SAME_SHORT_WEAK_ROOM_IS_VISIBLE_WITHOUT_ASSUMING_ITS_OTHER_TIME_CAP_IS_A_HORIZON_R3
import TOD4_TOD5_S1_ACTUAL_THE_SAME_WEAK_HEIGHT_BASEPOINT_CARRIES_NEARBY_REAL_HORIZON_CAPS_CONTINUOUSLY_IN_THE_SEPARATED_COPY

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The true short flow moves continuously through its own copied
time fibre, not only through the projected physical fibre. -/
theorem ActualS1ShortClosedWeakRoom.actual_own_working_vertical_is_continuous_in_the_copied_topology
    {Y : Type*} [TopologicalSpace Y]
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    {τ : X→ℝ} {e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A)}
    {D : Set Y} {P F E : Set X} (W : ActualS1ShortClosedWeakRoom U φ r A τ e D P F E)
    (y : Y) (Y₀ : y∈W.O) : ContinuousOn (fun t=>W.f t y) W.J := by
  obtain ⟨u,_⟩ := W.repr y Y₀
  let h (t : W.J) : Icc (-r) r × U :=
    (⟨t.val-W.a,(W.motion y Y₀ t.val t.property).2.2.1⟩,⟨W.f W.a y,u⟩)
  have hc : Continuous h :=
    ((continuous_subtype_val.sub continuous_const).subtype_mk _).prodMk continuous_const
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (A.joint.comp hc).congr (fun t=>(W.motion y Y₀ t.val t.property).2.2.2)

/-- On the positive gap of the actual written short room, a cap
in its open copied buffer belongs to the corresponding real
visible horizon. Its opposite cap is unrestricted. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_own_active_cap_inside_the_true_buffer_is_on_its_signed_visible_horizon
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (B : Set X) (πC : Continuous π)
    (vis : ∀ q∈E,π q∈H.outside)
    (exactCopy : ∀ q∈B∩closure E,π q∈H.outside→q∈E)
    (x : SpaceModel) (X : x∈N.Z) (G : N.lo x<N.hi x)
    (t : ℝ) (T₀ : t∈W.J) (B₀ : W.f t (e.symm x)∈B) :
    (t=N.lo x→π (W.f t (e.symm x))∈H.Hminus) ∧
    (t=N.hi x→π (W.f t (e.symm x))∈H.Hplus) := by
  let y := e.symm x
  have EY : e y=x := e.right_inv (N.ZE X)
  have YO : y∈W.O := by rw [N.Oread]; exact ⟨x,X,rfl⟩
  have YD : y∈D := (N.visible y YO).1.mpr (by rwa [EY])
  obtain ⟨δ,δ₀,J⟩ := Metric.mem_nhds_iff.mp (W.Jo.mem_nhds T₀)
  let I := Ioo (t-δ) (t+δ)
  have T₁ : t∈I := ⟨by linarith only [δ₀],by linarith only [δ₀]⟩
  have IJ : I⊆W.J := by
    intro a A'
    apply J
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [A'.1],by linarith only [A'.2]⟩
  have copied : ContinuousAt (fun s=>W.f s y) t :=
    (W.actual_own_working_vertical_is_continuous_in_the_copied_topology y YO).continuousAt (W.Jo.mem_nhds T₀)
  have geom (a : ℝ) (A' : a∈I) (b : ℝ) (B' : b∈I) (L : a<b) :
      Chronological H.g H.timeDirection (π (W.f a y)) (π (W.f b y)) := by
    have ZZ : Icc a b⊆W.J := fun _ Q=>IJ ⟨A'.1.trans_le Q.1,Q.2.trans_lt B'.2⟩
    exact Relation.TransGen.single (N.actual_same_written_weak_room_has_true_future_vertical_pieces_on_every_internal_interval x X a b L ZZ)
  obtain ⟨lo,hi⟩ := actualS1_the_same_short_weak_room_selects_each_actual_active_horizon_without_classifying_the_opposite_cap
    H π U φ r A τ id D P T E W y ⟨YD,YO⟩ I isOpen_Ioo IJ t T₁ vis
    (fun q Q E' R=>exactCopy q ⟨E'.symm ▸ B₀,Q⟩ R) copied (πC.continuousAt.comp copied) geom
  rw [(N.ends y).1,EY] at lo
  rw [(N.ends y).2,EY] at hi
  exact ⟨lo,hi⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1ShortClosedWeakRoom.actual_own_working_vertical_is_continuous_in_the_copied_topology
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_own_active_cap_inside_the_true_buffer_is_on_its_signed_visible_horizon
