import integration_tod3.RecoveryActualGreenRadialTests

/-! Compact divergence testing on the same three-dimensional
physical chart, without assuming a Green-product representation of the
Maxwell angular current. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_exterior_divergence_free_compact_test
    (Ω : Set SpaceModel) (_O : IsOpen Ω) (W : Ix3→SpaceModel→ℝ) (χ : SpaceModel→ℝ)
    (Hs : ContDiff ℝ 1 χ) (Hk : HasCompactSupport χ) (Ho : tsupport χ⊆Ω)
    (localC : ∀ x∈Ω,∀ i,ContDiffAt ℝ 1 (W i) x)
    (div : ∀ x∈Ω,(∑ i : Ix3,normCutSpatialPartial (W i) x i)=0) :
    (∫ x,∑ i : Ix3,normCutSpatialPartial χ x i*W i x)=0 := by
  let C := fun i (x : SpaceModel)=>χ x*W i x
  have sub (i : Ix3) : tsupport (C i)⊆tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (show χ x*W i x=0 by rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
  have Sk (i : Ix3) : HasCompactSupport (C i) := Hk.of_isClosed_subset (isClosed_tsupport _) (sub i)
  have Sc (i : Ix3) : ContDiff ℝ 1 (C i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈Ω
    · exact Hs.contDiffAt.mul (localC x hx i)
    · have no : x∉tsupport χ := fun h=>hx (Ho h)
      have Z : ∀ᶠ y in 𝓝 x,y∉tsupport χ := (isClosed_tsupport χ).isOpen_compl.mem_nhds no
      refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
      apply Z.mono
      intro y hy
      change χ y*W i y=0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  have all (x : SpaceModel) :
      (∑ i : Ix3,normCutSpatialPartial (C i) x i)=∑ i : Ix3,normCutSpatialPartial χ x i*W i x := by
    by_cases hx : x∈Ω
    · have E (i : Ix3) : normCutSpatialPartial (C i) x i=
          χ x*normCutSpatialPartial (W i) x i+normCutSpatialPartial χ x i*W i x := by
        have K := (((Hs.differentiable one_ne_zero x).hasFDerivAt.mul
          ((localC x hx i).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
        change fderiv ℝ (fun y=>χ y*W i y) x=_ at K
        unfold normCutSpatialPartial
        change fderiv ℝ (fun y=>χ y*W i y) x _=_
        rw [K]
        simp only [add_apply,smul_apply,smul_eq_mul]
        ring
      simp only [E,Finset.sum_add_distrib,←Finset.mul_sum,div x hx,mul_zero,zero_add]
    · have no : x∉tsupport χ := fun h=>hx (Ho h)
      have D : normCutSpatialPartial χ x = fun _=>0 := by
        funext i
        unfold normCutSpatialPartial
        rw [fderiv_of_notMem_tsupport ℝ no]
        rfl
      have E (i : Ix3) : normCutSpatialPartial (C i) x i=0 := by
        have K : x∉tsupport (C i) := fun h=>no (sub i h)
        unfold normCutSpatialPartial
        rw [fderiv_of_notMem_tsupport ℝ K]
        rfl
      simp only [E,D,zero_mul,Finset.sum_const_zero]
  have I (i : Ix3) : Integrable (fun y=>normCutSpatialPartial (C i) y i) :=
    (((Sc i).fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      ((Sk i).fderiv_apply ℝ (endUnitAxis i))
  change (∫ x,∑ i : Ix3,normCutSpatialPartial χ x i*W i x)=0
  rw [←show (fun x=>∑ i : Ix3,normCutSpatialPartial (C i) x i)=
    (fun x=>∑ i : Ix3,normCutSpatialPartial χ x i*W i x) from funext all]
  rw [integral_finsetSum _ (fun i _=>I i)]
  apply Finset.sum_eq_zero
  intro i _
  exact actual_native_compact_directional_integral_zero (C i) (Sc i) (Sk i) (endUnitAxis i)

#print axioms rest_actual_exterior_divergence_free_compact_test
end
end EMClassification.Tod3.RestHarmonic