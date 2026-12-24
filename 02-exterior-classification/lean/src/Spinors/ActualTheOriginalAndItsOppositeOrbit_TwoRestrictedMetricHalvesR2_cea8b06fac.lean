import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart
import integration_tod3.SpinActualThePhysicalAtlasAndItsSpinLiftPullBackTogetherToTheLiteralCopyWithOppositeOrientationR2

/-! The literal signed-copy charts of the physical double identify
the restricted atlas with the homeomorphic pullback of the original
one, including all four chart fields and the full Gram functions.
Therefore the old lift and its oppositely oriented copy really live
on the two restrictions of the same doubled metric atlas. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Tod4 SpinClifford
noncomputable section
set_option autoImplicit false

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

private theorem actual_spatial_atlas_eq_if_the_entire_chart_and_Gram_functions_are_equal
    {M : Type*} [TopologicalSpace M] (A B : ActualSpatialMetricAtlas M)
    (c : A.chart=B.chart) (g : A.metric=B.metric) : A=B := by
  cases A
  cases B
  cases c
  cases g
  rfl

private theorem actual_spin_copy_metric_atlas_cast_preserves_every_coframe_and_quaternion
    {M : Type*} [TopologicalSpace M] {A B : ActualSpatialMetricAtlas M}
    (eq : A=B) (F : ActualC30RMarkedSpinLift B) :
    let G : ActualC30RMarkedSpinLift A := eq.symm ▸ F
    G.coframe=F.coframe ∧ G.lift=F.lift := by
  cases eq
  exact ⟨rfl,rfl⟩

variable {U : Set M} (Uo : IsOpen U) [Nonempty U] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_restricted_metric_atlas_of_a_literal_half_is_its_original_homeomorphic_copy
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) :
    A.restrictOpen U Uo=C.homeomorphCopiedAtlas e := by
  let B := A.restrictOpen U Uo
  obtain ⟨forward,back,_,source⟩ :=
    actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C c
  apply actual_spatial_atlas_eq_if_the_entire_chart_and_Gram_functions_are_equal
  · funext p
    change B.chart p=C.homeomorphCopiedChart e p
    refine OpenPartialHomeomorph.ext _ _ (forward p) ?_ ?_
    · intro y
      exact e.injective ((back p y).trans (C.homeomorphCopiedChart_back e p y).symm)
    · exact (source p).trans (C.homeomorphCopiedChart_source e p).symm
  · funext p
    exact h p

theorem actual_spin_the_original_and_reversed_frames_on_any_literally_registered_half_keep_all_native_quaternions
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p))
    (F : ActualC30RMarkedSpinLift C) (negative : Bool) :
    ∃ G : ActualC30RMarkedSpinLift (A.restrictOpen U Uo),
      (∀ p y,G.coframe p y=if negative then -F.coframe (e p) y else F.coframe (e p) y) ∧
      ∀ p q x,G.lift p q x=F.lift (e p) (e q) (e x) := by
  let H := if negative then F.negativeCoframeCopy else F
  let L := H.homeomorphCopiedSpinLift e
  have eq := actual_spin_the_restricted_metric_atlas_of_a_literal_half_is_its_original_homeomorphic_copy Uo e C c h
  let G : ActualC30RMarkedSpinLift (A.restrictOpen U Uo) := eq.symm ▸ L
  have read := actual_spin_copy_metric_atlas_cast_preserves_every_coframe_and_quaternion eq L
  change G.coframe=L.coframe ∧ G.lift=L.lift at read
  refine ⟨G,?_,?_⟩
  · intro p y
    rw [read.1]
    cases negative <;> rfl
  · intro p q x
    rw [read.2]
    cases negative <;> rfl

#print axioms actual_spin_the_restricted_metric_atlas_of_a_literal_half_is_its_original_homeomorphic_copy
#print axioms actual_spin_the_original_and_reversed_frames_on_any_literally_registered_half_keep_all_native_quaternions
end
end EMClassification.Tod3.SpinEnd
