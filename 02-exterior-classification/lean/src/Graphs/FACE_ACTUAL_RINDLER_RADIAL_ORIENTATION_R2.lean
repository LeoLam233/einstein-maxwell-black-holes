import TOD4_GRAPH_FACE_ACTUAL_RINDLER_RADIAL_JET_R2

/-! The true comparison graph has an orientation-preserving radial
coordinate. The derivative cannot change sign, and the sign is
fixed by the bounded hyperbolic phase of the very same graph. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualGraph_face_radial_derivative_positive_from_same_value_bounds
    (f : ℝ→ℝ) (h C : ℝ) (_h₀ : 0<h) (C₁ : 1≤C)
    (D : ∀ x∈Ioo 0 h,DifferentiableAt ℝ f x)
    (CD : ContinuousOn (deriv f) (Ioo 0 h))
    (NZ : ∀ x∈Ioo 0 h,deriv f x≠0)
    (bounds : ∀ x∈Ioo 0 h,x≤f x∧f x≤C*x) :
    ∀ x∈Ioo 0 h,0<deriv f x := by
  intro x X
  let a := x/(2*C)
  have C₀ : 0<C := by linarith only [C₁]
  have a₀ : 0<a := div_pos X.1 (by positivity)
  have ax : a<x := by
    apply (div_lt_iff₀ (show 0<2*C by positivity)).mpr
    nlinarith only [X.1,C₁,mul_nonneg X.1.le (sub_nonneg.mpr C₁)]
  have A : a∈Ioo 0 h := ⟨a₀,ax.trans X.2⟩
  have inc : Icc a x⊆Ioo 0 h := fun _ y=>⟨a₀.trans_le y.1,y.2.trans_lt X.2⟩
  have fC : ContinuousOn f (Icc a x) := fun y Y=>(D y (inc Y)).continuousAt.continuousWithinAt
  have fD : DifferentiableOn ℝ f (Ioo a x) := fun y Y=>
    (D y (inc ⟨Y.1.le,Y.2.le⟩)).differentiableWithinAt
  obtain ⟨y,Y,dy⟩ := exists_deriv_eq_slope f ax fC fD
  have ya : y∈Ioo 0 h := inc ⟨Y.1.le,Y.2.le⟩
  have price : C*a=x/2 := by dsimp [a]; field_simp [C₀.ne']
  have fpx : f a<f x := by
    have p := (bounds a A).2
    have q := (bounds x X).1
    linarith only [p,q,price,X.1]
  have dP : 0<deriv f y := dy ▸ div_pos (sub_pos.mpr fpx) (sub_pos.mpr ax)
  by_contra! neg
  have I : Icc y x⊆Ioo 0 h := fun _ z=>⟨ya.1.trans_le z.1,z.2.trans_lt X.2⟩
  obtain ⟨z,Z,dz⟩ := intermediate_value_Icc' Y.2.le (CD.mono I) ⟨neg,dP.le⟩
  exact NZ z (I Z) dz

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_face_radial_derivative_positive_from_same_value_bounds
