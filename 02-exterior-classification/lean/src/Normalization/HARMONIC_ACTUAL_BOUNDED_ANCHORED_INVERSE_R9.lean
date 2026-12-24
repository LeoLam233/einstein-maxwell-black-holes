import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_GLOBAL_POISSON_R9
import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_HESSIAN_GLOBAL_PRICE_R4
import TOD2_NORM_HARMONIC_ACTUAL_GRADIENT_READS_WHOLE_ORIGINAL_R4
import TOD2_NORM_HARMONIC_ACTUAL_GRADIENT_PRICE_FROM_HESSIAN
import TOD2_NORM_HARMONIC_ACTUAL_NATIVE_SMALL_POISSON_FIXED_POINT_R3

/-! The original one-anchor full-space Euclidean inverse has
the exact two weighted Hölder prices consumed by the physical
native chart. All three outputs concern the same Kf. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_source_price_enlarge
    (f:SpaceModel→ℝ) (p α A B:ℝ) (E:A≤B)
    (H:NormHarmonicSourcePrice p α A f) : NormHarmonicSourcePrice p α B f := by
  refine ⟨fun x=>(H.1 x).trans (mul_le_mul_of_nonneg_right E ?_),fun x y=>
    (H.2 x y).trans (mul_le_mul_of_nonneg_right E ?_)⟩
  · exact Real.rpow_nonneg (norm_harmonic_radius_positive x).le _
  · unfold normHarmonicPairPower
    have R := le_min (norm_harmonic_radius_positive x).le (norm_harmonic_radius_positive y).le
    exact mul_nonneg (Real.rpow_nonneg R _) (le_min zero_le_one
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) R) _))

set_option maxHeartbeats 1550000 in
theorem norm_actual_harmonic_bounded_original_anchored_inverse
    (χ:SpaceModel→ℝ) (χC:Continuous χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1)
    (Supp:∀y,2<‖y‖→χ y=0) (Flat:∀y,‖y‖≤1→χ y=1)
    (δ α L:ℝ) (δ0:0<δ) (δ1:δ<1) (a0:0<α) (a1:α<1) (L0:0≤L)
    (χH:∀y z,|χ y-χ z|≤L*‖y-z‖^α)
    (r:ℕ→ℝ) (r0:∀n,0<r n) (r1:∀n,r n≤1) (rt:Tendsto r atTop (𝓝 0)) :
    ∃C≥0,NormActualHarmonicAnchoredInversePrice δ α C := by
  obtain ⟨DH,DH0,PH⟩ := norm_actual_harmonic_anchored_Hessian_global_weighted_price χ χC χ0 χ1
    Supp Flat δ α L δ0 δ1 a0 a1 L0 χH r r0 r1 rt
  obtain ⟨DG,DG0,PG⟩ := norm_actual_harmonic_true_whole_gradient_uniform_weight δ δ0 δ1
  let P := ∑ j:Ix3,‖normActualEuclideanAxisProjection j‖
  have P0 : 0≤P := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let AG := (1+(2:ℝ)^(δ+1)+2*(2:ℝ)^α)*(DG+P*DH)
  let C := max DH AG
  refine ⟨C,DH0.trans (le_max_left _ _),?_⟩
  intro f A A0 H K
  obtain ⟨KC,Δ⟩ := norm_actual_harmonic_original_anchored_global_C2_and_Laplace χ χC χ0 χ1 Supp Flat
    δ α L A δ0 δ1 a0 a1 L0 A0 χH r r0 r1 rt f H
  have HH := PH f A A0 H KC
  have Hp (x:SpaceModel) (i j:Ix3) :
      |graphDir (endUnitAxis j) (graphDir (endUnitAxis i) K) x|≤DH*A*normHarmonicRadius x^(-δ-1) := by
    have W := (HH i j).1 x
    simpa only [normHarmonicPower,show -(1+δ)= -δ-1 by ring] using W
  have Fc := norm_actual_harmonic_weighted_source_continuous f (1+δ) α A
    (by linarith only [δ0]) a0 A0 H
  have F := norm_actual_Holder_price_implies_global_scalar_Holder f (1+δ) α A
    (by linarith only [δ0]) a0.le A0 H
  have χb (y:SpaceModel) : |χ y|≤1 := by rw [abs_of_nonneg (χ0 y)];exact χ1 y
  have G (x:SpaceModel) (i:Ix3) : |graphDir (endUnitAxis i) K x|≤DG*A*normHarmonicRadius x^(-δ) := by
    let R := normHarmonicRadius x/8
    let ell := fun y:SpaceModel=>R⁻¹ • (y-x)
    let χx := χ ∘ ell
    let u := normActualCenteredNewtonSource χ f x R
    have R0 : 0<R := div_pos (norm_harmonic_radius_positive x) (by norm_num)
    have lC : Continuous ell := by unfold ell;fun_prop
    have U : Continuous u := (χC.comp lC).mul Fc
    have Pl (y:SpaceModel) (Y:‖y‖≤R) : χx (x+y)=1 := by
      apply Flat
      change ‖R⁻¹ • ((x+y)-x)‖≤1
      rw [show x+y-x=y by abel,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),←div_eq_inv_mul]
      exact (div_le_one R0).2 Y
    have S := norm_actual_centered_Newton_compact_support χ f x R R0 Supp
    obtain ⟨B,B0,Bu,Bs⟩ := norm_actual_original_center_cutoff_compact_Holder χ f x R α A L
      R0 a0.le A0 L0 χb Supp χH F
    have T := norm_actual_same_compact_Holder_Newton_full_derivative_receipt u (‖x‖+2*R)
      α B a0 a1 B0 Bu Bs r r0 r1 rt
    have E := norm_actual_original_anchor_first_axis_reads_whole_same_gradient f χx x R δ A R0
      δ0 δ1 A0 Fc.measurable H.1 (χC.comp lC).measurable (fun y=>χ0 (ell y))
      (fun y=>χ1 (ell y)) Pl U S T.1 i (congr_fun (T.2.1 i) x)
    change normActualScalarAxisDir i K x=_ at E
    rw [norm_actual_scalar_axis_reads_same_fderiv K x i (KC.differentiable (by norm_num) x)] at E
    rw [E]
    have Q := norm_integral_le_integral_norm (μ:=(volume:Measure SpaceModel))
      (fun y=>graphNewtonGradient (x-y) i*f y)
    rw [Real.norm_eq_abs] at Q
    exact Q.trans (by simpa only [Real.norm_eq_abs] using (PG f A A0 Fc.measurable H.1 x i).2)
  refine ⟨KC,Δ,?_ ,?_⟩
  · intro i
    have J := norm_actual_harmonic_gradient_Holder_from_true_Hessian K δ α (DG*A) (DH*A)
      δ0.le a0.le a1.le (mul_nonneg DG0 A0) (mul_nonneg DH0 A0) KC G Hp i
    have L' : NormHarmonicSourcePrice δ α (AG*A) (graphDir (endUnitAxis i) K) := by
      convert J using 1
      unfold AG P
      ring
    exact norm_actual_harmonic_source_price_enlarge _ _ _ _ _
      (mul_le_mul_of_nonneg_right (le_max_right _ _) A0) L'
  · intro i j
    exact norm_actual_harmonic_source_price_enlarge _ _ _ _ _
      (mul_le_mul_of_nonneg_right (le_max_left _ _) A0) (HH j i)

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_bounded_original_anchored_inverse
