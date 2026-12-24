import TOD4_TOD5_S1_ACTUAL_ONE_FIXED_SMOOTHING_ACCURACY_PAYS_ALL_TRUE_RECEIVING_CHARTS_AND_PRESERVES_THEIR_COMMON_HEIGHT
import TOD4_TOD5_S1_ACTUAL_FINITE_SUBORDINATE_TRUE_HEIGHTS_GLUE_SMOOTHLY_AND_PRESERVE_THE_UNIFORM_HEIGHT_ERROR_ON_THE_SAME_BASE_R2

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

abbrev ActualS1BlendProduct := ℝ×SpaceModel

/-- One receiving chart and the prices fixed *before* taking
a smooth approximation. A chart can have a different native
pressure/cone or partition derivative bound from its peers. -/
structure ActualS1ReceivingPhysicalBlendRoom {Y : Type*} [TopologicalSpace Y]
    (N : Set Y) (f : Y→ℝ) where
  e : OpenPartialHomeomorph Y SpaceModel
  K : Set SpaceModel
  target : K⊆e.target
  window : MapsTo e.symm K N
  price : ActualS1NativeBlendPrice
  room : Set ActualS1BlendProduct
  g : ActualS1BlendProduct→ActualS1BlendProduct→L[ℝ]ActualS1BlendProduct→L[ℝ]ℝ
  metric : LipschitzOnWith price.metric g room
  buffered : ∀ x∈K,∀ t,|t-f (e.symm x)|≤price.tube→(t,x)∈room
  paid : (price.metric:ℝ)≤2*price.shift*price.orientation
  vertical : ∀ z∈room,g z (1,0) (1,0)≤0∧∀ v,g z (1,0) v=g z v (1,0)
  oriented : ∀ z∈room,∀ v : ActualS1BlendProduct,‖v‖=1→g z v v≤0→g z v (1,0)≤0→
    g z v (1,0)≤ -2*price.orientation

set_option maxHeartbeats 7500000 in
/-- The family of mollifications is sampled only after choosing the
common accuracy from all receiving rooms. One globally smooth
height pays the true unit-cone margin in every room, keeps the
actual old height on the fixed annulus, and incurs only the
preassigned value error. The approximants may be different
functions in different donor charts. -/
theorem actualS1_one_true_finite_blend_after_fixing_all_its_receiving_margins_keeps_its_original_annular_height
    {Y I J : Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (N A : Set Y) (NO : IsOpen N) (AN : A⊆N)
    (S : Finset I) (T : Finset J) (χ : I→Y→ℝ) (f : Y→ℝ)
    (R : J→ActualS1ReceivingPhysicalBlendRoom N f) (a : ℝ) (a₀ : 0<a)
    (mass : ∀ y∈N,∑ i∈S,χ i y=1) (positive : ∀ y∈N,∀ i∈S,0≤χ i y)
    (χS : ∀ i∈S,ContMDiffOn CutModel RModel ∞ (χ i) N)
    (χD : ∀ j∈T,∀ x∈(R j).K,∀ i∈S,DifferentiableAt ℝ (χ i∘(R j).e.symm) x)
    (χB : ∀ j∈T,∀ x∈(R j).K,∀ v : SpaceModel,
      (∑ i∈S,|fderiv ℝ (χ i∘(R j).e.symm) x v|)≤(R j).price.weights*‖v‖)
    (available : ∀ δ>0,∃ u : I→Y→ℝ,
      (∀ i∈S,∀ x∈N,x∈tsupport (χ i)→ContMDiffAt CutModel RModel ∞ (u i) x) ∧
      (∀ y∈A,∀ i∈S,y∈tsupport (χ i)→u i y=f y) ∧
      ∀ j∈T,∀ x∈(R j).K,∀ i∈S,(R j).e.symm x∈tsupport (χ i)→
        DifferentiableAt ℝ (u i∘(R j).e.symm) x ∧
        |u i ((R j).e.symm x)-f ((R j).e.symm x)|≤δ ∧
        ∀ v : ActualS1BlendProduct,
          (R j).g (u i ((R j).e.symm x),x) v v≤0→
          (R j).g (u i ((R j).e.symm x),x) v (1,0)<0→
          (R j).price.margin*‖v‖≤v.1-fderiv ℝ (u i∘(R j).e.symm) x v.2) :
    ∃ w : Y→ℝ,ContMDiffOn CutModel RModel ∞ w N ∧ EqOn w f A ∧
      ∀ j∈T,∀ x∈(R j).K,
        let w' := w∘(R j).e.symm
        |w' x-f ((R j).e.symm x)|≤a∧(w' x,x)∈(R j).room ∧
          ∀ v : ActualS1BlendProduct,‖v‖=1→(R j).g (w' x,x) v v≤0→(R j).g (w' x,x) v (1,0)≤0→
            (R j).price.margin/8≤v.1-fderiv ℝ w' x v.2 := by
  classical
  obtain ⟨δ,δ₀,δa,price⟩ := actualS1_one_positive_smoothing_accuracy_respects_every_real_finite_receiving_room
    T (fun j=>(R j).price) a a₀
  obtain ⟨u,uS,uA,read⟩ := available δ δ₀
  let w (y : Y) := ∑ i∈S,χ i y*u i y
  have wS : ContMDiffOn CutModel RModel ∞ w N :=
    actualS1_finite_subordinate_local_native_heights_glue_smoothly_on_their_actual_open_base S χ u N NO χS uS
  have same : EqOn w f A := by
    intro y Y
    have D := actualS1_finite_subordinate_height_gluing_preserves_the_same_uniform_height_error_and_fixed_annulus
      S χ u y (f y) 0 (mass y (AN Y)) (positive y (AN Y))
      (fun i I h=>by rw [uA y Y i I h,sub_self,abs_zero])
    exact sub_eq_zero.mp (abs_nonpos_iff.mp D)
  refine ⟨w,wS,same,?_⟩
  intro j J x X w'
  let R' := R j
  have all (z : SpaceModel) (Z : z∈R'.K) (i : I) (I' : i∈S) (A' : R'.e.symm z∈tsupport (χ i)) :=
    read j J z Z i I' A'
  obtain ⟨err,room,margin⟩ :=
    actualS1_one_true_manifold_partition_writes_the_final_strict_physical_blend_in_each_receiving_chart
      S χ u f R'.e N NO R'.K R'.target R'.window R'.price δ δ₀.le (price j J)
      mass positive (χD j J) (fun z Z i I Q=>(all z Z i I Q).1)
      (fun z Z i I Q=>(all z Z i I Q).2.1) (χB j J)
      R'.room R'.g R'.metric R'.buffered R'.paid R'.vertical R'.oriented
      (fun z Z i I Q=>(all z Z i I Q).2.2) x X
  exact ⟨err.trans δa,room,margin⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_true_finite_blend_after_fixing_all_its_receiving_margins_keeps_its_original_annular_height
