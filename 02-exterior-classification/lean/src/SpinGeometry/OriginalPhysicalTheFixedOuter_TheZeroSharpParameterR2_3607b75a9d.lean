import C30RTod5OneLateTrueGraphMakesItsOwnTemporalClockAcrossTheWholeCompactSharpFamilyR5
import TOD4_HORIZONTAL_SHARP_INVERSE_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- A fixed, truly timelike original outer orbit stays uniformly
timelike at the endpoint s=0. The invariant reading is A f/q²;
there is no simultaneous passage of the outer radius to infinity. -/
theorem c30rTod5_the_real_sharp_Killing_square_is_the_same_original_positive_radial_weight
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (S : s∈Icc (0:ℝ) 1)
    (x : M) (ff : c30rOriginalF H x<1) :
    let f := c30rOriginalF H x
    let q := sharpQ (c30rSourceLambda s) f;
    -(c30rGlobalSharpTensor Q s x (H.T x) (H.T x)) = c30rSharpFactor Q s x * f / q^2 := by
  intro f q
  let A := c30rSharpFactor Q s x
  let c := sharpC (c30rSourceLambda s) f
  have gT : H.g x (H.T x) (H.T x)= -f := (neg_neg _).symm
  obtain ⟨l₀,l₁⟩ := c30rLambda_price s S
  have q₀ : 0<q := (sharp_parameters_positive _ _ l₀ l₁ ff).1
  have e : q^2+f*c=1 := sharpQc_identity (c30rSourceLambda s) f
  rw [c30rGlobalSharpEval,gT]
  change -(A*(-f-c/q^2*((-f)*(-f))))=A*f/q^2
  field_simp [q₀.ne']
  linear_combination A*f*e

/-- The original fixed comparison sphere pays the real normalized
stationary-observer angle uniformly down to zero. The lapse in
the numerator is the actual graph's own measured pairing. This is
the compact fixed-sphere input, not an asymptotic estimate uniform
when the radius moves with s. -/
theorem c30rTod5_one_fixed_compact_original_outer_sphere_pays_one_true_stationary_observer_bound_for_all_physical_parameters
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (B : Set SpaceTimeModel) (Bc : IsCompact B)
    (src : ∀ z∈B,c30rInsideSource H p z)
    (f₀ : ℝ) (positive : 0<f₀)
    (fixed : ∀ z∈B,f₀≤c30rOriginalF H (c30rSourceRoom D p z) ∧
      c30rOriginalF H (c30rSourceRoom D p z)<1)
    (L₀ : ℝ) (Lpos : 0≤L₀) :
    ∃ β>0,∀ z∈B,∀ s∈Icc (0:ℝ) 1,
      let x := c30rSourceRoom D p z
      let G := c30rGlobalSharpTensor Q s x
      β≤ -G (H.T x) (H.T x) ∧
      ∀ n : TVec x, -G n (H.T x)≤L₀→
        -G n ((Real.sqrt (-G (H.T x) (H.T x)))⁻¹ • H.T x)≤ L₀/Real.sqrt β := by
  obtain ⟨a,b,M,a₀,b₀,M₀,price⟩ :=
    c30rTod5_true_native_compact_sharp_room_pays_its_own_positive_rank_and_old_Killing_bounds
      D Q p B Bc src (fun z Z=>(fixed z Z).2)
  let β := a*f₀
  have β₀ : 0<β := mul_pos a₀ positive
  refine ⟨β,β₀,?_⟩
  intro z Z s S x G
  let f := c30rOriginalF H x
  let q := sharpQ (c30rSourceLambda s) f
  let A := c30rSharpFactor Q s x
  have fpos : 0<f := positive.trans_le (fixed z Z).1
  have aA : a≤A := ((price z Z).2 s S).1
  obtain ⟨l₀,l₁⟩ := c30rLambda_price s S
  have q₀ : 0<q := (sharp_parameters_positive _ _ l₀ l₁ (fixed z Z).2).1
  have q₁ : q≤1 := sub_le_self _ (mul_nonneg l₀ fpos.le)
  have q₂ : q^2≤1 := by nlinarith only [q₁,mul_nonneg q₀.le (sub_nonneg.mpr q₁)]
  have βA : β≤A*f := mul_le_mul aA (fixed z Z).1 positive.le (a₀.le.trans aA)
  have M := c30rTod5_the_real_sharp_Killing_square_is_the_same_original_positive_radial_weight
    Q s S x (fixed z Z).2
  have low : β≤ -G (H.T x) (H.T x) := by
    rw [M]
    exact (le_div_iff₀ (sq_pos_of_pos q₀)).mpr ((mul_le_of_le_one_right β₀.le q₂).trans βA)
  refine ⟨low,?_⟩
  intro n N
  have pn : 0<Real.sqrt (-G (H.T x) (H.T x)) := Real.sqrt_pos.mpr (β₀.trans_le low)
  have m : Real.sqrt β≤Real.sqrt (-G (H.T x) (H.T x)) := Real.sqrt_le_sqrt low
  rw [map_smul,smul_eq_mul,←mul_neg,←div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right N pn.le).trans
    (div_le_div_of_nonneg_left Lpos (Real.sqrt_pos.mpr β₀) m)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_real_sharp_Killing_square_is_the_same_original_positive_radial_weight
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_compact_original_outer_sphere_pays_one_true_stationary_observer_bound_for_all_physical_parameters

