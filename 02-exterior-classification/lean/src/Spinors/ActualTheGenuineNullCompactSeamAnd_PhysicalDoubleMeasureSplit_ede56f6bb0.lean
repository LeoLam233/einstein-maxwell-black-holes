import integration_tod3.PairedFluxActualDoubleSeamTest
import integration_tod3.SpinActualFoldedDoubleCutoff
import integration_tod3.SpinActualReflectedMetricFacts
import integration_tod3.SpinActualOpenHalfMeasure

/-! The side measure split, dense union and copy pullback of the
actual double are consequences of the same physical metric, genuine
signed coordinate and real flattened collar charts. No Maxwell
field is involved, and the seam is never assigned a separate
surface measure in the bulk ∫_P. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_true_signed_compact_seam_has_zero_full_physical_volume_from_its_finite_real_collars
    {L : Type*} [Fintype L] (s : M→ℝ) (sc : Continuous s)
    (p : L→M) (O : L→Set M) (Om : ∀ i,MeasurableSet (O i))
    (inside : ∀ i,O i⊆(A.chart (p i)).source) (b : L→ℝ)
    (cover : {x : M | s x=0}⊆⋃ i,O i)
    (flat : ∀ i,(A.chart (p i)) '' (O i∩{x : M | s x=0})⊆
      SpinCompactness.actualSpaceCubeEquiv ⁻¹' (univ×ˢ({b i}:Set ℝ))) : A.volume {x : M | s x=0}=0 := by
  let Z := {x : M | s x=0}
  have Zm : MeasurableSet Z := (isClosed_eq sc continuous_const).measurableSet
  let C := fun i=>O i∩Z
  have E : Z⊆⋃ i,C i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨i,hi,hx⟩
  have c (i : L) : A.volume (C i)=0 :=
    actual_native_physical_compact_collar_seam_null A (p i) (C i) ((Om i).inter Zm)
      (inter_subset_left.trans (inside i)) (b i) (flat i)
  have Z0 : A.volume Z≤0 := by
    refine (measure_mono E).trans ?_
    simpa only [c,tsum_zero] using measure_iUnion_le (μ:=A.volume) C
  exact le_antisymm Z0 bot_le

theorem actual_spin_the_signed_original_double_and_its_true_isometry_produce_both_open_half_measures_and_the_dense_full_support
    (s : M→ℝ) (sc : Continuous s) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (anti : ∀ x,s (ρ x)= -s x) (null : A.volume {x : M | s x=0}=0)
    (original : IsPreconnected {x : M | 0<s x}) :
    let U := {x : M | 0<s x}
    let V := {x : M | s x<0}
    IsOpen U ∧ IsOpen V ∧ IsPreconnected U ∧ IsPreconnected V ∧
      Disjoint U V ∧ V=ρ '' U ∧ ρ ⁻¹' V=U ∧
      closure (U∪V)=univ ∧ A.volume.restrict U+A.volume.restrict V=A.volume ∧
      MeasurePreserving ρ (A.volume.restrict U) (A.volume.restrict V) := by
  intro U V
  have Uo : IsOpen U := isOpen_lt continuous_const sc
  have Vo : IsOpen V := isOpen_lt sc continuous_const
  have d : Disjoint U V := Set.disjoint_left.mpr (fun x hx hy=>
    (not_lt_of_ge (le_of_lt (show 0<s x from hx))) (show s x<0 from hy))
  have pre : ρ ⁻¹' V=U := by
    ext x
    change s (ρ x)<0 ↔ 0<s x
    rw [anti,neg_lt_zero]
  have im : V=ρ '' U := by
    rw [←pre,Set.image_preimage_eq_inter_range,ρ.surjective.range_eq,inter_univ]
  have Vp : IsPreconnected V := im.symm ▸ original.image ρ ρ.continuous.continuousOn
  have Z : {x : M | ¬x∈U∪V}={x : M | s x=0} := by
    ext x
    change (¬ (0<s x ∨ s x<0)) ↔ s x=0
    constructor
    · intro H
      rcases lt_trichotomy (s x) 0 with h|h|h
      · exact False.elim (H (Or.inr h))
      · exact h
      · exact False.elim (H (Or.inl h))
    · intro E h
      rw [E] at h
      exact h.elim (lt_irrefl _) (lt_irrefl _)
  have full : ∀ᵐ x ∂A.volume,x∈U∪V := by rw [ae_iff,Z,null]
  have dense : closure (U∪V)=univ := by
    let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have incl : (closure (U∪V))ᶜ⊆{x : M | s x=0} := by
      rw [←Z]
      exact compl_subset_compl_of_subset subset_closure
    have m : A.volume (closure (U∪V))ᶜ=0 := measure_mono_null incl null
    exact ((isClosed_closure.isOpen_compl : IsOpen (closure (U∪V))ᶜ).measure_pos _ ⟨x,hx⟩).ne' m
  have both := actual_double_two_halves_restrict_sum_of_same_volume A.volume Uo.measurableSet Vo.measurableSet d full
  have P := H.actual_reflection_preserves_own_physical_volume
  have MP : MeasurePreserving ρ (A.volume.restrict U) (A.volume.restrict V) := by
    refine ⟨P.measurable,?_⟩
    ext S hS
    rw [Measure.map_apply P.measurable hS,Measure.restrict_apply (P.measurable hS),Measure.restrict_apply hS]
    rw [←pre,←preimage_inter]
    exact (Measure.map_apply P.measurable (hS.inter Vo.measurableSet)).symm.trans
      (congrArg (fun m : Measure M=>m (S∩V)) P.map_eq)
  exact ⟨Uo,Vo,original,Vp,d,im,pre,dense,both,MP⟩

#print axioms actual_spin_the_true_signed_compact_seam_has_zero_full_physical_volume_from_its_finite_real_collars
#print axioms actual_spin_the_signed_original_double_and_its_true_isometry_produce_both_open_half_measures_and_the_dense_full_support
end
end EMClassification.Tod3.SpinEnd
