import integration_tod3.SpinActualOuterSameFrameFirstPrice
import integration_tod3.PairedFluxActualOuterEPlusWeakLimit
import integration_tod3.RestActualPhysicalMonopoleRays

/-! The exact radial derivative of the true P₂ on the harmonic end
is measured against the true moving coframe of that same graph. It
is not a Euclidean radial component inserted as a physical component. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford RestHarmonic RestNewton SwitchedFlux PairedGeometry
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_spin_directional_from_true_cartesian_axes
    (f : SpaceModel→ℝ) (x w : SpaceModel) :
    (fderiv ℝ f x) w=dot3 (fun i=>graphDir (endUnitAxis i) f x) w.ofLp := by
  nth_rw 1 [←sum_smul_endUnitAxis w]
  rw [map_sum]
  unfold dot3 graphDir
  simp only [map_smul,smul_eq_mul,Fin.sum_univ_three]
  ring

theorem actual_spin_radial_native_normalized_same_cartesian
    (h : SpatialCov2) (f : SpaceModel→ℝ) (x θ : SpaceModel) (r N : ℝ)
    (sy : ∀ i j,h x i j=h x j i)
    (po : ∀ V : V3,V≠0→0<spinPhysicalQuadratic (h x) V) :
    dot3 (N⁻¹ • actualNativeFrameD h f x)
      ((actualSpinCoframe (h x)).mulVec ((r:ℝ) • θ.ofLp))=
      (r/N)*dot3 (fun i=>graphDir (endUnitAxis i) f x) θ.ofLp := by
  let C := actualSpinCoframe (h x)
  let d := actualNativeFrameD h f x
  have H := actual_spin_native_directional_derivative_transfers h f x θ sy po
  change dot3 d (C.mulVec θ.ofLp)=_ at H
  rw [actual_spin_directional_from_true_cartesian_axes f x θ] at H
  rw [Matrix.mulVec_smul]
  change dot3 (N⁻¹ • d) (r • C.mulVec θ.ofLp)=_
  unfold dot3 at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [←H]
  simp only [div_eq_mul_inv]
  ring

theorem actual_outer_dot_same_cartesian_unit_radial_limit
    {X : Type*} {l : Filter X} (p θ : X→V3)
    (d : ∀ i,Tendsto (fun x=>p x i-θ x i) l (𝓝 0))
    (B : ∀ᶠ x in l,∀ i,|θ x i|≤1)
    (S : ∀ᶠ x in l,sq3 (θ x)=1) :
    Tendsto (fun x=>dot3 (p x) (θ x)) l (𝓝 1) := by
  have F (i : Ix3) : Tendsto (fun x=>(p x i-θ x i)*θ x i) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have H := continuous_abs.continuousAt.tendsto.comp (d i)
    simp only [abs_zero] at H
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ H
    filter_upwards [B] with x h
    rw [sub_zero,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h i)
  have G := (((F 0).add (F 1)).add (F 2)).add_const 1
  simp only [add_zero,zero_add] at G
  apply G.congr'
  filter_upwards [S] with x s
  unfold sq3 dot3 at s
  unfold dot3
  linear_combination -s

theorem actual_spin_outer_radial_P_over_actual_lapse_tends_one
    {X : Type*} {l : Filter X} (h : SpatialCov2) (P : SpaceModel→ℝ)
    (x θ : X→SpaceModel) (r N : X→ℝ)
    (sym : ∀ᶠ k in l,∀ i j,h (x k) i j=h (x k) j i)
    (pos : ∀ᶠ k in l,∀ V : V3,V≠0→0<spinPhysicalQuadratic (h (x k)) V)
    (L : Tendsto (fun k=>r k/N k) l (𝓝 1))
    (D : ∀ i,Tendsto (fun k=>graphDir (endUnitAxis i) P (x k)-(θ k) i) l (𝓝 0))
    (B : ∀ᶠ k in l,∀ i,|(θ k) i|≤1) (S : ∀ᶠ k in l,sq3 (θ k).ofLp=1) :
    Tendsto (fun k=>dot3 ((N k)⁻¹ • actualNativeFrameD h P (x k))
      ((actualSpinCoframe (h (x k))).mulVec (r k • (θ k).ofLp))) l (𝓝 1) := by
  have H := L.mul (actual_outer_dot_same_cartesian_unit_radial_limit _
    (fun k=>(θ k).ofLp) D B S)
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [sym,pos] with k sy po
  exact (actual_spin_radial_native_normalized_same_cartesian h P (x k) (θ k) (r k) (N k) sy po).symm

#print axioms actual_spin_directional_from_true_cartesian_axes
#print axioms actual_spin_radial_native_normalized_same_cartesian
#print axioms actual_outer_dot_same_cartesian_unit_radial_limit
#print axioms actual_spin_outer_radial_P_over_actual_lapse_tends_one
end
end EMClassification.Tod3.SpinEnd