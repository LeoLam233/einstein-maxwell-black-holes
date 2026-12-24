import TOD4_S1_ACTUAL_TEMPORAL_STRICT_DUAL_DETECTS_CAUSAL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A cooriented defining differential for the actual old cut is
strictly positive on the whole real future cone. Positivity on its
one selected future column suffices because the kernel is the
actual spacelike tangent plane. -/
theorem actualS1_same_spacelike_kernel_orients_whole_future_cone
    (B : ChartBilinear) (self : ∀ u v,B u v=B v u)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (V w : SpaceTimeModel)
    (VN : B V V<0) (VL : 0<ℓ V)
    (K : ∀ u,u≠0→ℓ u=0→0<B u u)
    (wN : B w w≤0) (wV : B w V<0) :
    0<ℓ w := by
  by_contra! W
  let z := -(ℓ w)/(ℓ V)
  have Z0 : 0≤z := div_nonneg (neg_nonneg.mpr W) VL.le
  let u := w+z • V
  have U : ℓ u=0 := by
    change ℓ (w+z • V)=0
    rw [map_add,map_smul,smul_eq_mul,show z*ℓ V= -(ℓ w) from div_mul_cancel₀ _ VL.ne',add_neg_cancel]
  have uV : B u V<0 := by
    change B (w+z • V) V<0
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    exact add_neg_of_neg_of_nonpos wV (mul_nonpos_of_nonneg_of_nonpos Z0 VN.le)
  have u0 : u≠0 := by
    intro Z
    rw [Z,map_zero,zero_apply] at uV
    exact (lt_irrefl _ uV)
  have E : B u u≤0 := by
    change B (w+z • V) (w+z • V)≤0
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,self V w]
    have A := mul_nonpos_of_nonneg_of_nonpos Z0 wV.le
    have D := mul_nonpos_of_nonneg_of_nonpos Z0 (mul_nonpos_of_nonneg_of_nonpos Z0 VN.le)
    linarith only [wN,A,D]
  exact E.not_gt (K u u0 U)

/-- The transverse-written chart has the literal old tangent range
as conormal kernel. This eliminates an independent causal
coorientation premise when charting the embedded spacelike cut. -/
theorem actualS1_same_cut_chart_inverse_conormal_kernel
    (J : SpaceModel→L[ℝ]SpaceTimeModel) (v : SpaceTimeModel)
    (D : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (ℓ : SpaceTimeModel→L[ℝ]ℝ)
    (read : ∀ x,D x=x.1 • v+J x.2) (clock : ∀ x,ℓ (D x)=x.1) :
    ∀ w,ℓ w=0↔w∈LinearMap.range J.toLinearMap := by
  intro w
  constructor
  · intro W
    have P := clock (D.symm w)
    rw [D.apply_symm_apply,W] at P
    refine ⟨(D.symm w).2,?_⟩
    have H := D.apply_symm_apply w
    rw [read,←P,zero_smul,zero_add] at H
    exact H
  · rintro ⟨x,rfl⟩
    have Q := clock (0,x)
    change ℓ (J x)=0
    simpa only [read,zero_smul,zero_add] using Q

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_spacelike_kernel_orients_whole_future_cone
#print axioms EMClassification.Tod4.actualS1_same_cut_chart_inverse_conormal_kernel
