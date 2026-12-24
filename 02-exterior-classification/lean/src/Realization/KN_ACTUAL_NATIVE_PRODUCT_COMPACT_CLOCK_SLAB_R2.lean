import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_OBSERVATIONS_R2

/-! The slab in the actual whole-sphere KN exterior is compact in
its true product topology. The lower radius is strictly outside the
root, so compactness does not mistakenly use a boundary point. -/
namespace EMClassification.KNConverse
open Set Function Metric
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_unit_direction_true_compact_space : CompactSpace KNUnitDirection := by
  let X : Set Spatial := {n|spatialDot n n=1}
  have D : Continuous (fun n:Spatial=>spatialDot n n) :=
    continuous_finsetSum _ (fun i _=>(continuous_apply i).mul (continuous_apply i))
  have XC : IsClosed X := isClosed_eq D continuous_const
  have B : X⊆closedBall (0:Spatial) 1 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have I : x 0^2+x 1^2+x 2^2=1 := by
      change spatialDot x x=1 at hx
      simpa only [spatialDot,Fin.sum_univ_three,←pow_two] using hx
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    simp only [Real.norm_eq_abs]
    have J : x i^2≤1 := by
      fin_cases i <;> dsimp <;> nlinarith only [I,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
    by_contra! contra
    have U : 1 < (|x i|)^2 := by nlinarith only [contra,sq_nonneg (|x i|-1)]
    rw [sq_abs] at U
    exact (not_lt_of_ge J) U
  exact isCompact_iff_compactSpace.mp ((isCompact_closedBall (0:Spatial) 1).of_isClosed_subset XC B)

theorem kn_actual_pinned_radial_interval_compact (P:Parameters)
    (a b:ℝ) (A:outer P<a) :
    IsCompact {x:Ioi (outer P)|x.val∈Icc a b} := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : Icc a b→Ioi (outer P) := fun x=>⟨x.val,A.trans_le x.property.1⟩
  have C : Continuous f := continuous_subtype_val.subtype_mk _
  have E : range f={x:Ioi (outer P)|x.val∈Icc a b} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro h
      exact ⟨⟨x.val,h⟩,Subtype.ext rfl⟩
  rw [←E]
  exact isCompact_range C

def knActualNativeClockSlab (P:Parameters) (τ₀ τ₁ r₀ r₁:ℝ) : Set (KNExteriorCarrier P) :=
  {z|z.1∈Icc τ₀ τ₁∧z.2.1.val∈Icc r₀ r₁}

theorem kn_actual_true_BL_clock_and_radial_slab_compact (P:Parameters)
    (τ₀ τ₁ r₀ r₁:ℝ) (h:outer P<r₀) :
    IsCompact (knActualNativeClockSlab P τ₀ τ₁ r₀ r₁) := by
  let _ : CompactSpace KNUnitDirection := kn_actual_unit_direction_true_compact_space
  have R := kn_actual_pinned_radial_interval_compact P r₀ r₁ h
  have K := (isCompact_Icc (a:=τ₀) (b:=τ₁)).prod (R.prod (isCompact_univ : IsCompact (univ:Set KNUnitDirection)))
  exact K.of_isClosed_subset
    (isClosed_Icc.preimage continuous_fst |>.inter
      (isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    (fun x E=>⟨E.1,E.2,mem_univ _⟩)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_unit_direction_true_compact_space
#print axioms EMClassification.KNConverse.kn_actual_pinned_radial_interval_compact
#print axioms EMClassification.KNConverse.kn_actual_true_BL_clock_and_radial_slab_compact
