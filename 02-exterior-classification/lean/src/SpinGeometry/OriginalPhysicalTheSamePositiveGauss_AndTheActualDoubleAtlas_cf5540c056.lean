import C30RSeatSpin.OriginalPhysicalTheSameRegularNormalAndCorotatingAngularLabelsPayTheSmoothSignedGraphOverlapAndItsExactMetricR3
import C30RSeatSpin.OriginalPhysicalTheActualLocalOverlappingFiniteGraphRoomsConstructOnePhysicalDoubledAtlasAndItsOriginalReflection

/-! On the original side the two real crossing charts compare through
the same Gauss chart of their physical overlap point. On the copy
they compare through their own physical reflections. The metric
comparison at the actual seam follows by continuity in the genuine
regular normal direction. No fourth-dimensional continuation must
agree with a different continuation away from its original room. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem the_same_original_positive_Gauss_atlas_and_actual_local_reflections_build_the_whole_doubled_metric_atlas_without_any_additional_seam_Gram_data
    {X Q I E : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set X) (uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q) (C : ActualSpatialMetricAtlas Q)
    (cr : ∀ p q x,x∈(C.chart p).source→x∈(C.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>C.chart q ((C.chart p).symm y)) (C.chart p x))
    (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    (s : X→ℝ) (side : U={x|0<s x}) (flip : ∀x,s (ρ x)= -s x)
    (K : I→ActualSpinMetricDoubleRoom X) (T : I→(SpaceModel≃L[ℝ](ℝ×E))) (c : I→ℝ)
    (normalRead : ∀ i x,x∈(K i).chart.source→(T i ((K i).chart x)).1=c i*s x)
    (covers : ∀x,x∉U→ρ x∉U→∃i,x∈(K i).chart.source)
    (keeps : ∀i x,x∈(K i).chart.source→ρ x∈(K i).chart.source)
    (reflect : ∀i x,x∈(K i).chart.source→(K i).compatibleAt ((K i).copy ρ) x)
    (smooth : ∀i j x,x∈(K i).chart.source→x∈(K j).chart.source→
      ContDiffAt ℝ ∞ ((K j).chart ∘ (K i).chart.symm) ((K i).chart x)) :
    let O := actualSpinNativeOriginalDoubleInteriorRoom U uo e C
    (∀i p x,x∈(K i).chart.source→x∈(O p).chart.source→
      (O p).compatibleAt (K i) x ∧ (K i).compatibleAt (O p) x) →
    ∃ A : ActualSpatialMetricAtlas X,Nonempty (ActualNativeSpatialIsometry A ρ) ∧
      (∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U uo e C p ∧
        A.metric p.val=C.metric (e p)) ∧
      (∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf U uo e C p) ∧
        A.metric (ρ p.val)=C.metric (e p)) ∧
      (∀p q x,x∈(A.chart p).source→x∈(A.chart q).source→
        ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) ∧
      ∀x,x∉U→ρ x∉U→∃i,x∈(K i).chart.source ∧ A.chart x=(K i).chart ∧ A.metric x=(K i).gram := by
  intro O original
  have sep (x:X) (hx:x∈U) : ρ x∉U := by
    rw [side] at hx ⊢
    change 0<s x at hx
    change ¬(0<s (ρ x))
    rw [flip]
    linarith only [hx]
  have posPair (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source)
      (u:x∈U) : (K i).compatibleAt (K j) x := by
    let p : U := ⟨x,u⟩
    have hp : x∈(O p).chart.source :=
      actual_spin_the_original_positive_chart_contains_its_actual_center U uo e C p
    exact ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hi hp
      (original i p x hi hp).2 (original j p x hj hp).1
  have negPair (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source)
      (u:ρ x∈U) : (K i).compatibleAt (K j) x := by
    have ri := keeps i x hi
    have rj := keeps j x hj
    have hiR : x∈((K i).copy ρ).chart.source := by
      rw [ActualSpinMetricDoubleRoom.copy_source]
      exact ri
    have hjR : x∈((K j).copy ρ).chart.source := by
      rw [ActualSpinMetricDoubleRoom.copy_source]
      exact rj
    have mid := ((K i).compatibleAt_copy (K j) ρ x).mpr (posPair i j (ρ x) ri rj u)
    have last := ((K j).compatibleAt_uncopy ρ inv x).mpr (reflect j (ρ x) rj)
    exact ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hi hjR
      (ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hi hiR (reflect i x hi) mid) last
  have off (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source) (nz:s x≠0) :
      (K i).compatibleAt (K j) x := by
    by_cases h : 0<s x
    · exact posPair i j x hi hj (side.symm ▸ h)
    · have neg : s x<0 := lt_of_le_of_ne (le_of_not_gt h) nz
      have hρ : ρ x∈U := by rw [side]; change 0<s (ρ x); rw [flip]; exact neg_pos.mpr neg
      exact negPair i j x hi hj hρ
  have glue (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source) :
      (K i).compatibleAt (K j) x :=
    the_same_actual_signed_spatial_chart_gram_relation_extends_from_nonzero_normal_to_its_original_finite_seam
      (T i) (K i) (K j) (fun x=>c i*s x) (normalRead i) (smooth i j)
      (fun y yi yj hr=> (off i j y yi yj (fun er=>hr (by simp only [er,mul_zero]))).2) x hi hj
  exact actual_spin_the_one_original_metric_and_its_true_locally_overlapping_crossings_construct_the_exact_doubled_atlas_and_actual_isometry
    U uo e C cr ρ inv sep K covers glue keeps reflect original

#print axioms the_same_original_positive_Gauss_atlas_and_actual_local_reflections_build_the_whole_doubled_metric_atlas_without_any_additional_seam_Gram_data
end
end EMClassification.Tod3.SpinEnd
