import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_HORIZONTAL_DENSITY_FLUX_R2

open Set Filter Function Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators Matrix
namespace EMClassification.Tod4
noncomputable section

/-- The maximum graph equation for the original horizontal
shift is exactly div_gamma(ζ(dv+θ))=0 on this same chart.
The equality is differentiated as an actual germ, including
the base metric's density. -/
theorem actualOuter_same_horizontal_maximality_reads_actual_orbit_weighted_PDE
    (h γ G : SpatialCov2) (v : SpaceModel→ℝ) (Λ σ : SpaceModel→ℝ)
    (θ V u X : SpaceModel→Ix3→ℝ) (x : SpaceModel)
    (γdet : 0<(γ x).det)
    (γD : ∀ i j,DifferentiableAt ℝ (fun y=>γ y i j) x)
    (γS : ∀ᶠ y in 𝓝 x,(γ y).transpose=γ y)
    (E : ∀ᶠ y in 𝓝 x,
      0<Λ y ∧ 0<(G y).det ∧ IsUnit (γ y).det ∧
      G y=( (Λ y)^2)⁻¹ • γ y ∧
      V y=σ y • (fun j=>normCutSpatialPartial v y j+θ y j) ∧
      (∀ i j,h y i j=G y i j-V y i*V y j) ∧ (G y) *ᵥ u y=V y ∧
      0<1-V y ⬝ᵥ u y ∧
      X y=(-(Λ y*(Real.sqrt (1-V y ⬝ᵥ u y))⁻¹^2)) • u y) :
    let ζ := fun y=>σ y/Real.sqrt (1-V y ⬝ᵥ u y)
    let W := fun y i=>ζ y*(actualGraphOuterWeightedGradient γ v y i+
      actualGraphOuterRaisedShift γ θ y i)
    (∀ i,DifferentiableAt ℝ (fun y=>W y i) x) →
    horizontalDensitizedDivergence (actualHorizontalChartDensity h) X x=0 →
    actualHorizontalIntrinsicDivergence γ W x=0 := by
  intro ζ W WD maxwl
  have dens (i : Ix3) :
      (fun y=>actualHorizontalChartDensity h y*X y i)=ᶠ[𝓝 x]
        fun y=> -(actualHorizontalChartDensity γ y*W y i) := by
    filter_upwards [E] with y H
    rcases H with ⟨L,G0,C0,SC,VS,HS,R,P,S⟩
    have read := actualOuter_same_horizontal_flux_is_native_orbit_weighted_gradient
      (h y) (G y) (γ y) (fun j=>normCutSpatialPartial v y j+θ y j) (V y) (u y) (X y)
      (Λ y) (σ y) L G0 C0 SC VS HS R P S i
    have sum : ((γ y)⁻¹ *ᵥ (fun j=>normCutSpatialPartial v y j+θ y j)) i=
        actualGraphOuterWeightedGradient γ v y i+actualGraphOuterRaisedShift γ θ y i := by
      change (∑ j : Ix3,(γ y)⁻¹ i j*(normCutSpatialPartial v y j+θ y j))=_
      simp only [mul_add,Finset.sum_add_distrib,actualGraphOuterWeightedGradient,actualGraphOuterRaisedShift]
    rw [sum] at read
    change Real.sqrt (h y).det * X y i = -(Real.sqrt (γ y).det*(ζ y*(_+_)))
    rw [read]
    change -(_*ζ y*(_+_))=_
    ring
  have d (i : Ix3) :
      fderiv ℝ (fun y=>actualHorizontalChartDensity h y*X y i) x (horizontalSpatialAxis i)=
      -fderiv ℝ (fun y=>actualHorizontalChartDensity γ y*W y i) x (horizontalSpatialAxis i) := by
    let f : SpaceModel→ℝ := fun y=>actualHorizontalChartDensity γ y*W y i
    have D : HasFDerivAt f (fderiv ℝ f x) x :=
      ((actualHorizontal_density_chart_partial γ x i γdet γD).1.mul (WD i)).hasFDerivAt
    rw [(dens i).fderiv_eq]
    change fderiv ℝ (-f) x (horizontalSpatialAxis i)= -(fderiv ℝ f x (horizontalSpatialAxis i))
    rw [D.neg.fderiv,_root_.neg_apply]
  unfold horizontalDensitizedDivergence at maxwl
  simp_rw [d] at maxwl
  rw [Finset.sum_neg_distrib,actualHorizontal_density_divergence_true γ W x γdet γD γS WD] at maxwl
  have hdet : 0<(h x).det := by
    obtain ⟨_,g,_,_,_,hs,rr,pp,_⟩ := E.self_of_nhds
    rw [actualOuter_same_horizontal_rank_one_determinant (h x) (G x) (u x) (V x) hs rr]
    exact mul_pos g pp
  have R := (div_eq_zero_iff.mp maxwl).resolve_right
    (Real.sqrt_pos.mpr hdet).ne'
  exact (mul_eq_zero.mp (neg_eq_zero.mp R)).resolve_left
    (Real.sqrt_pos.mpr γdet).ne'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_horizontal_maximality_reads_actual_orbit_weighted_PDE