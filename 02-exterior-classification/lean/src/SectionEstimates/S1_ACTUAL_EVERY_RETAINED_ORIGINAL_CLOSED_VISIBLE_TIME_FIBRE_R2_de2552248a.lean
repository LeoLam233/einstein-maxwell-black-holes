import TOD6_HORIZON_ACTUAL_SEPARATED_DENSE_ACTUAL_INTERIOR
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EACH_LABEL_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Every actual retained label in the interior of the original
compact carrier is in the closure of its own open copied
exterior. The approach is in the original separated topology,
so a different physical branch cannot pay this receipt. -/
theorem ClassificationInput.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (f : K→M) (_fC : Continuous f) (Q : Set M) (_Qo : IsOpen Q)
      (k : K) (_kI : k.val∈interior K) (_kQ : f k∈Q),
      f k∈closure (Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))) := by
  intro L K f fC Q Qo k kI kQ
  let D : Set L := {z : L|z.point∈H.outside}
  have d : Dense D := by
    refine original_actual_separated_interior_dense_from_persistent_labeled_windows H.outside ?_
    intro l
    obtain ⟨B⟩ := H.original_exterior_actual_atlas_window_at_all_closure
      (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
    obtain ⟨U,V,W,Uo,_,_,_,VD,_,Z,G,P⟩ :=
      original_actual_persistent_windows_per_label_for_joint H.outside l B.U B.V B.W B.openU B.center B.pairing
    exact ⟨U,V,W,Uo,VD,⟨Z,G⟩,P⟩
  apply mem_closure_iff_nhds.mpr
  intro U U₀
  have F : f ⁻¹' (U∩Q)∈𝓝 k := fC.continuousAt.tendsto (inter_mem U₀ (Qo.mem_nhds kQ))
  rw [nhds_subtype_eq_comap] at F
  obtain ⟨W,W₀,W₁⟩ := mem_comap.mp F
  obtain ⟨x,X,D'⟩ := mem_closure_iff_nhds.mp (d k.val) (W∩interior K)
    (inter_mem W₀ (isOpen_interior.mem_nhds kI))
  let z : K := ⟨x,interior_subset X.2⟩
  have N : f z∈U∩Q := W₁ (show z.val∈W from X.1)
  exact ⟨f z,N.1,N.2,⟨z,⟨X.2,D'⟩,rfl⟩⟩

/-- In a genuine temporal product, an original labelled point
in the selected exterior closure has its own physical clock
inside the closed visible interval. This applies at any
retained cut label in a chart overlap, not just that chart's
chosen center. -/
theorem actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
    {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (γ : OpenPartialHomeomorph (ℝ×Y) D) (E : Set D)
    (J : Set ℝ) (V : Set Y) (Jo : IsOpen J) (Vo : IsOpen V) (JV : J×ˢV⊆γ.source)
    (l r : Y→ℝ) (lC : ContinuousOn l V) (rC : ContinuousOn r V)
    (read : ∀ t∈J,∀ y∈V, γ (t,y)∈E↔l y<t∧t<r y)
    (t : ℝ) (y : Y) (T : t∈J) (Yv : y∈V) (X : γ (t,y)∈closure E) :
    t∈Icc (l y) (r y) := by
  let U := J×ˢV
  have Uo : IsOpen U := Jo.prod Vo
  have qU : (t,y)∈U := ⟨T,Yv⟩
  have lU : ContinuousOn (l∘(Prod.snd : ℝ×Y→Y)) U :=
    lC.comp continuous_snd.continuousOn (fun _ X=>X.2)
  have rU : ContinuousOn (r∘(Prod.snd : ℝ×Y→Y)) U :=
    rC.comp continuous_snd.continuousOn (fun _ X=>X.2)
  have inc (P : Set (ℝ×Y)) (Po : IsOpen P) (qP : (t,y)∈P) (PU : P⊆U) :
      ∃ q∈P,γ q∈E := by
    have Z : γ (t,y)∈γ '' P := ⟨(t,y),qP,rfl⟩
    have W : IsOpen (γ '' P) := γ.isOpen_image_of_subset_source Po (PU.trans JV)
    obtain ⟨z,⟨q,Q,rfl⟩,Z'⟩ := mem_closure_iff_nhds.mp X (γ '' P) (W.mem_nhds Z)
    exact ⟨q,Q,Z'⟩
  constructor
  · by_contra B
    let P : Set (ℝ×Y) := U∩{q|q.1<l q.2}
    have Po : IsOpen P := by
      let L := (fun q : ℝ×Y=>q.1) - l∘Prod.snd
      have O : IsOpen (U∩L⁻¹' Iio 0) :=
        (continuous_fst.continuousOn.sub lU).isOpen_inter_preimage Uo isOpen_Iio
      convert O using 1
      ext q
      apply and_congr_right
      intro _
      change q.1<l q.2↔q.1-l q.2<0
      exact sub_neg.symm
    obtain ⟨q,Q,Z⟩ := inc P Po ⟨qU,lt_of_not_ge B⟩ inter_subset_left
    exact (lt_asymm Q.2 ((read q.1 Q.1.1 q.2 Q.1.2).mp Z).1)
  · by_contra B
    let P : Set (ℝ×Y) := U∩{q|r q.2<q.1}
    have Po : IsOpen P := by
      let L := r∘(Prod.snd : ℝ×Y→Y) - (fun q=>q.1)
      have O : IsOpen (U∩L⁻¹' Iio 0) :=
        (rU.sub continuous_fst.continuousOn).isOpen_inter_preimage Uo isOpen_Iio
      convert O using 1
      ext q
      apply and_congr_right
      intro _
      change r q.2<q.1↔r q.2-q.1<0
      exact sub_neg.symm
    obtain ⟨q,Q,Z⟩ := inc P Po ⟨qU,lt_of_not_ge B⟩ inter_subset_left
    exact (lt_asymm Q.2 ((read q.1 Q.1.1 q.2 Q.1.2).mp Z).2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
#print axioms EMClassification.actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval

