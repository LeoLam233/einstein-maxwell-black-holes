import TOD4_TOD5_S1_ACTUAL_LOCAL_NATIVE_INWARD_LAUNCH_GIVES_TRUE_ALL_CHART_LABELLED_ODE_PATHS_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- A real compact launch room, recording the same local flow
as a jointly continuous family of original all-chart paths. -/
structure ActualS1CompactInwardODELaunchRoom
    (H : ClassificationInput (M:=M) (S:=S))
    (O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))
    (v : (x : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))→TVec x.point)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) where
  K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
  Kc : IsCompact K
  center : l∈interior K
  r : ℝ
  r0 : 0<r
  b : K×Icc (0:ℝ) r→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  bc : Continuous b
  P : (x : K)→ActualS1OriginalInwardODEPath H O v x.val r
  same : ∀ x t,(P x).b t=b (x,t)

set_option maxHeartbeats 2600000 in
/-- Finite genuine local flow rooms of the same inward field yield
one common positive snapshot which is a closed embedding of the
original compact labelled set into the actual exterior. Forward
uniqueness glues overlapping launch rooms. Backward uniqueness
distinguishes the two original labels even if their starting
ambient projections were identical. -/
theorem ClassificationInput.actualS1_one_common_true_inward_snapshot_embeds_original_compact_labels_in_D
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (O K : Set L) (v : (x : L)→TVec x.point) (_Kc : IsCompact K)
      (R : (x : K)→ActualS1CompactInwardODELaunchRoom H O v x.val),
      (∀ x∈O,∀ p : M,x.point∈(extChartAt STModel p).source→
        let e := extChartAt STModel p
        ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ 1 A (e x.point) ∧
          (fun y : L=>chartForward p y.point (v y))=ᶠ[𝓝 x](fun y : L=>A (e y.point))) →
      ∃ (δ : ℝ) (δ0 : 0<δ) (J : Finset K) (B : ∀ j∈J,δ<(R j).r) (i : K→H.outside),
        IsClosedEmbedding i ∧
        (K⊆⋃ j∈J,interior (R j).K) ∧
        ∀ (j : K) (J' : j∈J) (x : K) (X : x.val∈interior (R j).K),
          (i x).val=((R j).b (⟨x.val,interior_subset X⟩,⟨δ,δ0.le,(B j J').le⟩)).point := by
  classical
  intro L O K v Kc R smooth
  let U (j : K) := interior (R j).K
  have cov : K⊆⋃ j : K,U j := fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,(R ⟨x,X⟩).center⟩
  obtain ⟨J,cover⟩ := Kc.elim_finite_subcover U (fun _=>isOpen_interior) cov
  have common (A : Finset K) : ∃ δ>0,∀ i∈A,δ<(R i).r := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i A Ni IH =>
      obtain ⟨δ,δ0,B⟩ := IH
      have R0 := (R i).r0
      refine ⟨min δ ((R i).r/2),lt_min δ0 (half_pos R0),fun j J'=>?_⟩
      rcases Finset.mem_insert.mp J' with rfl|J'
      · exact (min_le_right _ _).trans_lt (half_lt_self R0)
      · exact (min_le_left _ _).trans_lt (B j J')
  obtain ⟨δ,δ0,B⟩ := common J
  have picked (x : K) : ∃ j∈J,x.val∈U j := by
    obtain ⟨j,H⟩ := mem_iUnion.mp (cover x.property)
    obtain ⟨J',X⟩ := mem_iUnion.mp H
    exact ⟨j,J',X⟩
  let time (j : K) (J' : j∈J) : Icc (0:ℝ) (R j).r := ⟨δ,δ0.le,(B j J').le⟩
  let snap (j : K) (J' : j∈J) (x : (R j).K) : H.outside :=
    ⟨((R j).b (x,time j J')).point,by
      rw [←(R j).same x (time j J')]
      exact ((R j).P x).kept (time j J') |>.2 δ0⟩
  have snapc (j : K) (J' : j∈J) : Continuous (snap j J') :=
    (OriginalExteriorSideGerm.point_continuous.comp ((R j).bc.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  choose j jJ jU using picked
  let i (x : K) := snap (j x) (jJ x) ⟨x.val,interior_subset (jU x)⟩
  have eq (j k : K) (J' : j∈J) (K' : k∈J) (x : K) (X : x.val∈U j) (Y : x.val∈U k) :
      snap j J' ⟨x.val,interior_subset X⟩=snap k K' ⟨x.val,interior_subset Y⟩ := by
    let a : (R j).K := ⟨x.val,interior_subset X⟩
    let b : (R k).K := ⟨x.val,interior_subset Y⟩
    have U := ((R j).P a).actualS1_two_original_inward_paths_are_unique_and_read_back_on_their_shared_positive_time
      ((R k).P b) smooth
    have T : δ∈Ioo (0:ℝ) (min (R j).r (R k).r) := ⟨δ0,lt_min (B j J') (B k K')⟩
    apply Subtype.ext
    change ((R j).b (a,time j J')).point=((R k).b (b,time k K')).point
    rw [←(R j).same a (time j J'),←(R k).same b (time k K'),
      ((R j).P a).read (time j J'),((R k).P b).read (time k K')]
    exact U.1 rfl T
  have same (j' : K) (J' : j'∈J) (x : K) (X : x.val∈U j') :
      i x=snap j' J' ⟨x.val,interior_subset X⟩ :=
    eq (j x) j' (jJ x) J' x (jU x) X
  have ic : Continuous i := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let k := j x
    have I : k∈J := jJ x
    let W : Set K := Subtype.val ⁻¹' U k
    have Wo : IsOpen W := isOpen_interior.preimage continuous_subtype_val
    let a : W→(R k).K := fun y=>⟨y.val.val,interior_subset y.property⟩
    have ac : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have h : ContinuousOn i W := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have E : (fun y : W=>i y.val)=snap k I∘a := funext fun y=>same k I y.val y.property
      change Continuous (fun y : W=>i y.val)
      rw [E]
      exact (snapc k I).comp ac
    exact h.continuousAt (Wo.mem_nhds (jU x))
  have inj : Injective i := by
    intro x y E
    let X : (R (j x)).K := ⟨x.val,interior_subset (jU x)⟩
    let Y : (R (j y)).K := ⟨y.val,interior_subset (jU y)⟩
    have A := ((R (j x)).P X).actualS1_two_original_inward_paths_are_unique_and_read_back_on_their_shared_positive_time
      ((R (j y)).P Y) smooth
    have G : ((R (j x)).P X).f δ=((R (j y)).P Y).f δ := by
      have Z := congrArg Subtype.val E
      change ((R (j x)).b (X,time (j x) (jJ x))).point=((R (j y)).b (Y,time (j y) (jJ y))).point at Z
      rw [←(R (j x)).same X (time (j x) (jJ x)),←(R (j y)).same Y (time (j y) (jJ y)),
        ((R (j x)).P X).read (time (j x) (jJ x)),((R (j y)).P Y).read (time (j y) (jJ y))] at Z
      exact Z
    exact Subtype.ext (A.2 δ ⟨δ0,lt_min (B _ (jJ x)) (B _ (jJ y))⟩ G)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  exact ⟨δ,δ0,J,B,i,ic.isClosedEmbedding inj,cover,fun j' J' x X=>congrArg Subtype.val (same j' J' x X)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_common_true_inward_snapshot_embeds_original_compact_labels_in_D
