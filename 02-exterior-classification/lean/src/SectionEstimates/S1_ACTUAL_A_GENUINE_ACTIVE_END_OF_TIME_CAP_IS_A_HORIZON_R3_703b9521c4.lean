import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8
import TOD4_TOD5_S1_ACTUAL_AN_ACTIVE_COPIED_HEIGHT_WITH_ITS_ORIGINAL_INTERIOR_LABEL_IS_A_GENUINE_VISIBLE_ORDINARY_HORIZON_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S X Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [TopologicalSpace Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 4200000 in
/-- A working active weak contact uses only a short positive
piece of its own true interior vertical. The opposite cap could
be artificial and need not belong to the time room or to an
original horizon. At the single contact the recovered separated
label is used only to read actual exterior nonmembership. -/
theorem actualS1_the_same_short_weak_room_selects_each_actual_active_horizon_without_classifying_the_opposite_cap
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A))
    (D : Set Y) (P F E : Set X) (W : ActualS1ShortClosedWeakRoom U φ r A τ e D P F E)
    (y : Y) (Y₀ : y∈D∩W.O) (I : Set ℝ) (Io : IsOpen I) (IW : I⊆W.J)
    (t : ℝ) (J : t∈I)
    (vis : ∀ q∈E,π q∈H.outside)
    (cl : ∀ q∈closure E, q=W.f t y → (π q∈H.outside→q∈E))
    (copied : ContinuousAt (fun s=>W.f s y) t)
    (phys : ContinuousAt (fun s=>π (W.f s y)) t)
    (chron : ∀ a∈I,∀ b∈I,a<b→Chronological H.g H.timeDirection (π (W.f a y)) (π (W.f b y))) :
    (t=W.lo y→π (W.f t y)∈H.Hminus)∧(t=W.hi y→π (W.f t y)∈H.Hplus) := by
  obtain ⟨gap,R,_,_,_⟩ := W.positive y Y₀
  have side (s : ℝ) (Sj : s∈W.J) (Sg : s∈Ioo (W.lo y) (W.hi y)) :
      W.f s y∈E∧π (W.f s y)∈H.outside := by
    have E' := (R s Sj).mp Sg
    exact ⟨E',vis _ E'⟩
  have existsRoom (V : Set ℝ) (h : t∈closure V) :
      (∀ s∈V,s∈I→s∈Ioo (W.lo y) (W.hi y)) →
      (∃ s∈V,s∈I)∧W.f t y∈closure E∧π (W.f t y)∈closure H.outside := by
    intro incl
    have close (S : Set ℝ) (S₀ : S∈𝓝 t) : ∃ s∈V,s∈I∧s∈S := by
      obtain ⟨s,S',vs⟩ := mem_closure_iff_nhds.mp h _ (inter_mem (Io.mem_nhds J) S₀)
      exact ⟨s,vs,S'.1,S'.2⟩
    refine ⟨?_,?_,?_⟩
    · obtain ⟨s,S,Sj,_⟩ := close univ univ_mem
      exact ⟨s,S,Sj⟩
    · apply mem_closure_iff_nhds.mpr
      intro N NN
      obtain ⟨s,S,Sj,Sn⟩ := close _ (copied.tendsto NN)
      exact ⟨W.f s y,Sn,(side s (IW Sj) (incl s S Sj)).1⟩
    · apply mem_closure_iff_nhds.mpr
      intro N NN
      obtain ⟨s,S,Sj,Sn⟩ := close _ (phys.tendsto NN)
      exact ⟨π (W.f s y),Sn,(side s (IW Sj) (incl s S Sj)).2⟩
  let V := Ioo (W.lo y) (W.hi y)
  have vc : closure V=Icc (W.lo y) (W.hi y) := closure_Ioo gap.ne
  constructor
  · intro Z
    have C : t∈closure V := by rw [vc,Z]; exact ⟨le_rfl,gap.le⟩
    obtain ⟨⟨s,S,Sj⟩,clE,clH⟩ := existsRoom V C (fun _ h _=>h)
    have no : π (W.f t y)∉H.outside := by
      intro T
      have B := (R t (IW J)).mpr (cl _ clE rfl T)
      have e : W.lo y<t := B.1
      rw [Z] at e
      exact (lt_irrefl _) e
    have E := (actualS1_an_active_endpoint_outside_the_DOC_uses_its_real_timelike_vertical_to_select_the_correct_visible_sheet
      H (π (W.f t y)) clH no).1
    exact E ⟨π (W.f s y),(side s (IW Sj) S).2,chron t J s Sj (Z.symm ▸ S.1)⟩
  · intro Z
    have C : t∈closure V := by rw [vc,Z]; exact ⟨gap.le,le_rfl⟩
    obtain ⟨⟨s,S,Sj⟩,clE,clH⟩ := existsRoom V C (fun _ h _=>h)
    have no : π (W.f t y)∉H.outside := by
      intro T
      have B := (R t (IW J)).mpr (cl _ clE rfl T)
      have e : t<W.hi y := B.2
      rw [Z] at e
      exact (lt_irrefl _) e
    have E := (actualS1_an_active_endpoint_outside_the_DOC_uses_its_real_timelike_vertical_to_select_the_correct_visible_sheet
      H (π (W.f t y)) clH no).2
    exact E ⟨π (W.f s y),(side s (IW Sj) S).2,chron s Sj t J (Z.symm ▸ S.2)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_short_weak_room_selects_each_actual_active_horizon_without_classifying_the_opposite_cap
