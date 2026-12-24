import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PAST_ORDINARY_ATLAS_WINDOW

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- In an actual one-branch chart, every original label reads the
whole exterior germ. The empty side cannot carry a genuine label. -/
theorem actualS1_only_branch_reads_full_exterior_germ
    {X : Type*} [TopologicalSpace X] (E : Set X) (p : X)
    (A : OriginalLocalExteriorBranchPair E p) (neg : A.neg=∅)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) (L : l.point=p) :
    l.germ=𝓝[E] p := by
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E p A l L with ⟨_,P⟩|⟨N,_⟩
  · rw [P]
    apply le_antisymm (nhdsWithin_mono _ A.pos_in)
    have mem : A.pos∈𝓝[E] p := by
      filter_upwards [(show ∀ᶠ x in 𝓝[E] p,x∈A.window from nhdsWithin_le_nhds A.window_nhds),
        (self_mem_nhdsWithin : E∈𝓝[E] p)] with x X Y
      have H := A.cover ⟨Y,X⟩
      simpa [neg] using H
    exact le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr mem)
  · simp [neg] at N

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Preserve the empty second side of the physical signed-height
construction, which the older mere-existence theorem erases. -/
theorem ClassificationInput.actualS1_true_ordinary_future_box_has_empty_second_side
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p∈H.HplusClosed) (vis : p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ B : OriginalLocalExteriorBranchPair H.outside p, B.neg=∅ := by
  obtain ⟨L,b,_,hLip,_,_,_,hRead⟩ := H.actual_visible_future_horizon_DOC_bounded_graph hp vis
  let J := fluxBoxFrame 1 (by norm_num)
  let R := ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ
  let P := originalActualAffineChartToAmbient p (R.trans (J.trans L))
  have read : ∀ᶠ w : SpaceModel × ℝ in 𝓝 0, P w∈H.outside ↔ w.2<b w.1 := by
    have hR : Tendsto R (𝓝 0) (𝓝 (0,0)) := by
      have h := R.continuous.continuousAt (x:=0)
      change Tendsto R (𝓝 0) (𝓝 (0:ℝ × SpaceModel))
      simpa only [ContinuousAt,map_zero] using h
    filter_upwards [hR.eventually hRead] with w hw
    rw [original_actual_affine_chart_to_ambient_exact]
    exact hw
  obtain ⟨W,hW,Wo,W0⟩ := _root_.mem_nhds_iff.mp read
  let A := (P.restrOpen W Wo).symm
  have Q0 := original_actual_affine_chart_to_ambient_zero p (R.trans (J.trans L))
  have C0 : (0:SpaceModel × ℝ)∈(P.restrOpen W Wo).source := ⟨Q0.1,W0⟩
  have Cq : (P.restrOpen W Wo) (0:SpaceModel × ℝ)=p := by
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact Q0.2
  have pA : p∈A.source := Eq.mp (congrArg (fun q : M=>q∈A.source) Cq)
    ((P.restrOpen W Wo).map_source C0)
  let e : OpenPartialHomeomorph M (SpaceModel × ℝ) :=
    A.transHomeomorph (originalOrdinaryActualHeightFlatten b hLip.continuous)
  let Q : Set (SpaceModel × ℝ) := {w|0<(-1:ℝ)*w.2}
  have Qc : Convex ℝ Q := original_ordinary_actual_signed_halfspace_fixed_convex (-1)
  have Qo : IsOpen Q := isOpen_lt continuous_const (continuous_const.mul continuous_snd)
  have eA : e.source=A.source := rfl
  have re (q : M) (Y : q∈e.source) : q∈H.outside↔e q∈Q := by
    have qa : q∈A.source := eA ▸ Y
    have hQ := hW (A.map_source qa).2
    have eq : P (A q)=q := by
      have h := A.left_inv qa
      change (P.restrOpen W Wo) (A q)=q at h
      rwa [OpenPartialHomeomorph.coe_restrOpen] at h
    change P (A q)∈H.outside↔(A q).2<b (A q).1 at hQ
    rw [eq] at hQ
    change q∈H.outside ↔ 0<(-1:ℝ)*((A q).2-b (A q).1)
    exact hQ.trans (by constructor <;> intro h <;> linarith)
  let V := e.source ∩ e ⁻¹' Q
  have Vp : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Qo
  have VE : V⊆H.outside := fun _ X=>(re _ X.1).mpr X.2
  have CV : H.outside∩e.source⊆V := fun _ X=>⟨X.2,(re _ X.2).mp X.1⟩
  have v (x : M) (X : x∈e.source) : x∈V↔e x∈Q :=
    ⟨fun Y=>Y.2,fun Y=>⟨X,Y⟩⟩
  exact ⟨originalLocalExteriorBranchPairOfSingle H.outside p V e.source
    (e.open_source.mem_nhds (eA.symm ▸ pA)) Vp VE CV
    (original_corner_written_convex_model_cofinal_connected_refinements e Q Qc p
      (eA.symm ▸ pA) V v),rfl⟩

theorem ClassificationInput.actualS1_each_true_ordinary_label_is_full_exterior_germ
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (ordinary : (p∈H.HplusClosed ∧ p∈chronoFuture H.g H.timeDirection H.saturatedEnd) ∨
      (p∈H.HminusClosed ∧ p∈chronoPast H.g H.timeDirection H.saturatedEnd))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (L : l.point=p) :
    l.germ=𝓝[H.outside] p := by
  rcases ordinary with ⟨hp,V⟩|⟨hp,V⟩
  · obtain ⟨B,neg⟩ := H.actualS1_true_ordinary_future_box_has_empty_second_side hp V
    exact actualS1_only_branch_reads_full_exterior_germ _ _ B neg l L
  · have P : p∈H.horizonTimeReverse.HplusClosed := by rwa [H.horizonTimeReverse_future_horizon]
    have F : p∈chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection
        H.horizonTimeReverse.saturatedEnd := by rwa [H.horizonTimeReverse_chronoFuture]
    have K := H.horizonTimeReverse.actualS1_true_ordinary_future_box_has_empty_second_side P F
    rw [H.horizonTimeReverse_outside] at K
    obtain ⟨B,neg⟩ := K
    exact actualS1_only_branch_reads_full_exterior_germ _ _ B neg l L

end
end EMClassification
#print axioms EMClassification.actualS1_only_branch_reads_full_exterior_germ
#print axioms EMClassification.ClassificationInput.actualS1_true_ordinary_future_box_has_empty_second_side
#print axioms EMClassification.ClassificationInput.actualS1_each_true_ordinary_label_is_full_exterior_germ
