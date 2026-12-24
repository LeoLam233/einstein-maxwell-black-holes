import TOD2_NORM_HARMONIC_ACTUAL_HOLDER_CORE_SCALED_DERIVATIVES_R4
import TOD2_NORM_HARMONIC_ACTUAL_RECEIVING_TAIL_READS_ORIGINAL_HESSIAN_R4
import TOD2_NORM_HARMONIC_ACTUAL_NO_RECENTER_HESSIAN_R3
import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_TWO_POINT_GLOBAL_R2

/-! Combine the real moving core Hessian and the same separated
tail on one receiving ball. One ball anchor is used for the two
nearby evaluation points, so the Hölder estimate does not
differentiate the moving cutoff. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1250000 in
theorem norm_actual_harmonic_anchored_Hessian_global_weighted_price
    (χ:SpaceModel→ℝ) (χC:Continuous χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1)
    (Supp:∀y,2<‖y‖→χ y=0) (Flat:∀y,‖y‖≤1→χ y=1)
    (δ α L:ℝ) (δ0:0<δ) (δ1:δ<1) (a0:0<α) (a1:α<1) (L0:0≤L)
    (χH:∀y z,|χ y-χ z|≤L*‖y-z‖^α)
    (r:ℕ→ℝ) (r0:∀n,0<r n) (r1:∀n,r n≤1) (rt:Tendsto r atTop (𝓝 0)) :
    ∃ D≥0,∀ (f:SpaceModel→ℝ) (A:ℝ),0≤A→NormHarmonicSourcePrice (1+δ) α A f→
      let K := normActualHarmonicAnchoredNewton f
      ContDiff ℝ 2 K→∀ i j:Ix3,NormHarmonicSourcePrice (1+δ) α (D*A)
        (graphDir (endUnitAxis j) (graphDir (endUnitAxis i) K)) := by
  let p := 1+δ
  have p0 : 0≤p := by unfold p;linarith only [δ0]
  have χb (y:SpaceModel) : |χ y|≤1 := by rw [abs_of_nonneg (χ0 y)];exact χ1 y
  obtain ⟨B,B0,BP⟩ := norm_actual_Newton_scaled_Holder_core_Hessian_and_trace χ χb Supp
    α p L a0 a1 p0 L0 χH r r0 r1 rt
  obtain ⟨C,C0,CP⟩ := norm_actual_harmonic_same_moving_tail_Hessian_holder δ α δ0 δ1 a0.le a1.le
  let D := (B+C)+(B*(8:ℝ)^α+C)+2*(B+C)*(64:ℝ)^α
  refine ⟨D,by unfold D;positivity,?_⟩
  intro f A A0 F K KC i j
  let H := graphDir (endUnitAxis j) (graphDir (endUnitAxis i) K)
  let R := fun x=>normHarmonicRadius x/8
  let χx := fun x y=>χ ((R x)⁻¹ • (y-x))
  let u := fun x=>normActualCenteredNewtonSource χ f x (R x)
  let w := fun x y=>(1-χx x y)*f y
  have Fc := norm_actual_harmonic_weighted_source_continuous f p α A p0 a0 A0 F
  have F' := norm_actual_harmonic_uncapped_source_price p α A f A0 F
  have core := BP f A A0 F'
  have R0 (x:SpaceModel) : 0<R x := div_pos (norm_harmonic_radius_positive _) (by norm_num)
  have χc (x:SpaceModel) : Continuous (χx x) := by
    have E : Continuous (fun y:SpaceModel=>(R x)⁻¹ • (y-x)) := by fun_prop
    exact χC.comp E
  have PL (x y:SpaceModel) (Y:‖y‖≤R x) : χx x (x+y)=1 := by
    apply Flat
    rw [show x+y-x=y by abel,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (R0 x).le),
      ←div_eq_inv_mul]
    exact (div_le_one (R0 x)).2 Y
  have Wm (x:SpaceModel) : Measurable (w x) := (measurable_const.sub (χc x).measurable).mul Fc.measurable
  have W (x:SpaceModel) := (norm_actual_harmonic_anchored_split_any_receiving_cutoff f (χx x)
    δ A δ0 δ1 A0 Fc.measurable F.1 (χc x).measurable (fun y=>χ0 _) (fun y=>χ1 _)).2.1
  have Wraw (x y:SpaceModel) (Y:y≠0) : |w x y|≤A*‖y‖^(-p) := by
    have E : ‖y‖≤normHarmonicRadius y := by unfold normHarmonicRadius;linarith
    exact (W x y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr Y) E (neg_nonpos.mpr p0)) A0)
  have D1 : normActualScalarAxisDir i K=graphDir (endUnitAxis i) K :=
    funext fun y=>norm_actual_scalar_axis_reads_same_fderiv K y i (KC.differentiable (by norm_num) y)
  have D2 (y:SpaceModel) : DifferentiableAt ℝ (graphDir (endUnitAxis i) K) y :=
    ((KC.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero y
  have read (x z:SpaceModel) (Z:‖z‖<R x/4) :
      H (x+z)=graphDir (endUnitAxis j) (graphDir (endUnitAxis i) (graphNewtonConvolution (u x))) (x+z)+
        normActualMovingTailHessian (w x) x z i j := by
    have m := (norm_actual_harmonic_receiving_true_axis_hessian_split f (χx x) x (R x) δ A
      (R0 x) δ0 δ1 A0 Fc.measurable F.1 (χc x).measurable (fun y=>χ0 _) (fun y=>χ1 _)
      (PL x) ((χc x).mul Fc) (norm_actual_centered_Newton_compact_support χ f x (R x) (R0 x) Supp)
      (core x).1 z Z i j).2.deriv
    change normActualScalarAxisDir j (normActualScalarAxisDir i K) (x+z)=
      graphDir (endUnitAxis j) (graphDir (endUnitAxis i) (graphNewtonConvolution (u x))) (x+z)+
      (∫ y,({v:SpaceModel|normHarmonicRadius x/8<‖v‖}:Set SpaceModel).indicator
        (fun y=>graphNewtonHessian (z-y) i j*w x (x+y)) y) at m
    rw [D1,norm_actual_scalar_axis_reads_same_fderiv _ _ j (D2 _),
      norm_actual_moving_tail_Hessian_integral_translate] at m
    exact m
  have zero (x:SpaceModel) : ‖(0:SpaceModel)‖<R x/4 := by
    rw [norm_zero]
    exact div_pos (R0 x) (by norm_num)
  have bound (x:SpaceModel) : |H x|≤((B+C)*A)*normHarmonicRadius x^(-p) := by
    have E := read x 0 (zero x)
    have Bx := (core x).2.2.1 (0:SpaceModel) j i
    have Cx := (CP (w x) A A0 (Wm x) (Wraw x) x i j).1
    simp only [add_zero,smul_zero] at E Bx
    rw [E]
    exact ((abs_add_le _ _).trans (add_le_add Bx Cx)).trans_eq (by
      change B*A*normHarmonicRadius x^(-p)+C*A*normHarmonicRadius x^(-p)=_
      ring)
  have near (x y:SpaceModel) (Y:‖x-y‖≤normHarmonicRadius x/64) :
      |H x-H y|≤((B*(8:ℝ)^α+C)*A)*
        (normHarmonicRadius x^(-p)*(‖x-y‖/normHarmonicRadius x)^α) := by
    let z := y-x
    let v := (R x)⁻¹ • z
    have z0 : x+z=y := by unfold z;abel
    have zR : ‖z‖≤normHarmonicRadius x/64 := by simpa only [z,norm_sub_rev] using Y
    have Z : ‖z‖<R x/4 := by
      have P := norm_harmonic_radius_positive x
      unfold R
      linarith only [zR,P]
    have Z' : ‖z‖≤normHarmonicRadius x/16 := by linarith only [zR,norm_harmonic_radius_positive x]
    have RV : R x • v=z := by
      unfold v
      rw [smul_smul,mul_inv_cancel₀ (R0 x).ne',one_smul]
    have VN : (‖v‖:ℝ)=(8:ℝ)*(‖z‖/normHarmonicRadius x) := by
      unfold v
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (R0 x).le)]
      unfold R
      rw [inv_div,div_eq_mul_inv]
      ring
    have E := read x z Z
    have E0 := read x 0 (zero x)
    simp only [add_zero] at E0
    rw [z0] at E
    let U := fun q=>graphDir (endUnitAxis j) (graphDir (endUnitAxis i) (graphNewtonConvolution (u x))) q
    have Bx := (core x).2.2.2 (0:SpaceModel) v j i
    simp only [smul_zero,add_zero,zero_sub,norm_neg] at Bx
    change |U x-U (x+R x • v)|≤B*A*normHarmonicRadius x^(-p)*‖v‖^α at Bx
    rw [RV,z0,VN,Real.mul_rpow (by norm_num) (div_nonneg (norm_nonneg _) (norm_harmonic_radius_positive x).le)] at Bx
    have Cx := (CP (w x) A A0 (Wm x) (Wraw x) x i j).2 z Z'
    rw [abs_sub_comm] at Cx
    let V := fun z=>normActualMovingTailHessian (w x) x z i j
    change H x=U x+V 0 at E0
    change H y=U y+V z at E
    rw [E0,E,show U x+V 0-(U y+V z)=(U x-U y)+(V 0-V z) by ring]
    calc
      _≤|U x-U y|+|V 0-V z| := abs_add_le _ _
      _≤(B*A*normHarmonicRadius x^(-p))*((8:ℝ)^α*(‖z‖/normHarmonicRadius x)^α)+
        C*A*(normHarmonicRadius x^(-p)*(‖z‖/normHarmonicRadius x)^α) :=
        add_le_add Bx Cx
      _=_ := by rw [show ‖z‖=‖x-y‖ by unfold z;exact norm_sub_rev y x];ring
  have W0 : 0≤(B+C)*A := mul_nonneg (add_nonneg B0 C0) A0
  have W1 : 0≤(B*(8:ℝ)^α+C)*A := by positivity
  have G := norm_actual_harmonic_global_price_from_scaled_near H p α 64 ((B+C)*A)
    ((B*(8:ℝ)^α+C)*A) p0 a0.le (by norm_num) W0 W1 bound near
  convert G using 1
  unfold D
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_anchored_Hessian_global_weighted_price
