import TOD4_GRAPH_ACTUAL_STATIONARY_ZERO_LAPSE_ORBIT_RESIDUAL

/-! On a limit patch, tangent original T generates the same short
orbit segment in the patch. Only the vertical Lipschitz price
of T and a first derivative bound for its actual regraph height
enter the homogeneous residual. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology
noncomputable section

set_option maxHeartbeats 1350000 in
theorem actualGraph_short_actual_stationary_orbit_stays_on_same_tangent_height
    (u : SpaceModel→ℝ) (p : ℝ→ℝ×SpaceModel) (T : ℝ×SpaceModel→ℝ×SpaceModel)
    (O : Set SpaceModel) (t₀ t₁ B C e : ℝ)
    (e₀ : 0<e) (B₀ : 0≤B) (C₀ : 0≤C) (short : ((1+B)*C)*e<1)
    (initial : (p 0).1=u (p 0).2)
    (HU : ∀ y∈O,DifferentiableAt ℝ u y)
    (N : ∀ y∈O,‖fderiv ℝ u y‖≤B)
    (box : ∀ s∈Icc (-e) e,(p s).2∈O ∧ (p s).1∈Icc t₀ t₁ ∧ u (p s).2∈Icc t₀ t₁)
    (dp : ∀ s∈Icc (-e) e,HasDerivAt p (T (p s)) s)
    (Z : ∀ y∈O,(T (u y,y)).1=(fderiv ℝ u y) (T (u y,y)).2)
    (V : ∀ y∈O,∀ r∈Icc t₀ t₁,∀ s∈Icc t₀ t₁,
      ‖T (r,y)-T (s,y)‖≤C*|r-s|) :
    ∀ s∈Icc (-e) e,(p s).1=u (p s).2 := by
  let ρ := fun t=>(p t).1-u (p t).2
  let r := fun t=>(T (p t)).1-(fderiv ℝ u (p t).2) (T (p t)).2
  let K := (1+B)*C
  have K₀ : 0≤K := mul_nonneg (by positivity) C₀
  have d (s : ℝ) (S : s∈Icc (-e) e) : HasDerivAt ρ (r s) s :=
    actualGraph_actual_lifted_orbit_defining_derivative u p T s (dp s S) (HU _ (box s S).1)
  have hom (s : ℝ) (S : s∈Icc (-e) e) : |r s|≤K*|ρ s| := by
    let y := (p s).2
    let q := (u y,y)
    let A := fderiv ℝ u y
    let c := T (p s)-T q
    have z := Z y (box s S).1
    have P : ‖c‖≤C*|ρ s| := by
      have L := V y (box s S).1 (p s).1 (box s S).2.1 (u y) (box s S).2.2
      exact L
    have c₁ : |c.1|≤‖c‖ := by
      rw [←Real.norm_eq_abs,Prod.norm_def]
      exact le_max_left _ _
    have c₂ : ‖c.2‖≤‖c‖ := by rw [Prod.norm_def];exact le_max_right _ _
    have b₂ : |A c.2|≤B*‖c‖ := by
      rw [←Real.norm_eq_abs]
      exact (A.le_opNorm _).trans (mul_le_mul (N y (box s S).1) c₂ (norm_nonneg _) B₀)
    have er : r s=c.1-A c.2 := by
      change (T (p s)).1-A (T (p s)).2=((T (p s)).1-(T q).1)-A ((T (p s)).2-(T q).2)
      rw [map_sub,z]
      ring
    rw [er]
    exact (abs_sub _ _).trans ((add_le_add c₁ b₂).trans (by
      unfold K
      have q := mul_le_mul_of_nonneg_left P (show 0≤1+B by positivity)
      nlinarith only [q]))
  intro s S
  exact sub_eq_zero.mp (actualGraph_short_orbit_residual_vanishes ρ r e K e₀ K₀ short
    (sub_eq_zero.mpr initial) d hom s S)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_short_actual_stationary_orbit_stays_on_same_tangent_height