import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_C1_SOURCE_PRICE_R2
import TOD2_NORM_HARMONIC_ACTUAL_FIXED_NEWTON_CUTOFF_R2

/-! One and the same exact exterior cutoff extends the actual long-range
coefficients, gives an arbitrarily small perturbation and leaves the
exterior PDE unchanged. No differentiability is used inside the original
end's inner wall. -/
namespace EMClassification
open Set Filter Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def normActualHarmonicExteriorCoefficient (χ f:SpaceModel→ℝ) (R:ℝ) : SpaceModel→ℝ :=
  fun x=>(1-χ (R⁻¹ • x))*f x

theorem norm_actual_harmonic_exterior_cut_same
    (χ f:SpaceModel→ℝ) (R:ℝ) (R0:0<R)
    (Dark:∀ y,2<‖y‖→χ y=0) (x:SpaceModel) (X:2*R<‖x‖) :
    normActualHarmonicExteriorCoefficient χ f R x=f x := by
  have H : 2<‖R⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),←div_eq_inv_mul,lt_div_iff₀ R0]
    exact X
  simp only [normActualHarmonicExteriorCoefficient,Dark _ H,sub_zero,one_mul]

theorem norm_actual_harmonic_exterior_cut_inner
    (χ f:SpaceModel→ℝ) (R:ℝ) (R0:0<R)
    (Plateau:∀ y,‖y‖≤1→χ y=1) (x:SpaceModel) (X:‖x‖≤R) :
    normActualHarmonicExteriorCoefficient χ f R x=0 := by
  have H : ‖R⁻¹ • x‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),←div_eq_inv_mul,div_le_one R0]
    exact X
  simp only [normActualHarmonicExteriorCoefficient,Plateau _ H,sub_self,zero_mul]

theorem norm_actual_harmonic_exterior_cut_same_smooth
    (χ f:SpaceModel→ℝ) (R R₀:ℝ) (Rp:0<R) (R₀R:R₀<R)
    (χS:ContDiff ℝ ∞ χ) (Plateau:∀ y,‖y‖≤1→χ y=1)
    (F:ContDiffOn ℝ ∞ f {x:SpaceModel|R₀<‖x‖}) :
    ContDiff ℝ ∞ (normActualHarmonicExteriorCoefficient χ f R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases X:‖x‖<R
  · have O : IsOpen {y:SpaceModel|‖y‖<R} := isOpen_lt continuous_norm continuous_const
    have E : normActualHarmonicExteriorCoefficient χ f R =ᶠ[𝓝 x] (fun _ :SpaceModel=>0) :=
      (show ∀ᶠ y in 𝓝 x,‖y‖<R from O.mem_nhds X).mono
        (fun y Y=>norm_actual_harmonic_exterior_cut_inner χ f R Rp Plateau y Y.le)
    exact contDiffAt_const.congr_of_eventuallyEq E
  · have O : IsOpen {y:SpaceModel|R₀<‖y‖} := isOpen_lt continuous_const continuous_norm
    have Y : x∈{y:SpaceModel|R₀<‖y‖} := R₀R.trans_le (le_of_not_gt X)
    have A : ContDiff ℝ ∞ (fun y:SpaceModel=>R⁻¹ • y) :=
      (R⁻¹ • ContinuousLinearMap.id ℝ SpaceModel).contDiff
    exact (contDiffAt_const.sub (χS.comp A).contDiffAt).mul ((F x Y).contDiffAt (O.mem_nhds Y))

theorem norm_actual_harmonic_exterior_cut_true_C1_price
    (χ f:SpaceModel→ℝ) (R R₀ p b A B:ℝ) (R1:1≤R) (R₀R:R₀<R)
    (_p0:0≤p) (b0:0≤b) (A0:0≤A) (B0:0≤B)
    (χS:ContDiff ℝ ∞ χ) (Plateau:∀ y,‖y‖≤1→χ y=1)
    (Dark:∀ y,2<‖y‖→χ y=0) (χV:∀y,0≤χ y ∧ χ y≤1)
    (χD:∀y,‖fderiv ℝ χ y‖≤B)
    (F:ContDiffOn ℝ ∞ f {x:SpaceModel|R₀<‖x‖})
    (FV:∀x,R₀<‖x‖→|f x|≤A*normHarmonicRadius x^(-p-b))
    (FD:∀x,R₀<‖x‖→‖fderiv ℝ f x‖≤A*normHarmonicRadius x^(-p-b-1)) :
    let u:=normActualHarmonicExteriorCoefficient χ f R
    let C:=(1+3*B)*A*R^(-b)
    ContDiff ℝ ∞ u ∧
    (∀x,|u x|≤C*normHarmonicRadius x^(-p)) ∧
    (∀x,‖fderiv ℝ u x‖≤C*normHarmonicRadius x^(-p-1)) := by
  intro u C
  have Rp : 0<R := zero_lt_one.trans_le R1
  have U := norm_actual_harmonic_exterior_cut_same_smooth χ f R R₀ Rp R₀R χS Plateau F
  have C0 : 0≤C := by unfold C;positivity
  refine ⟨U,?_,?_⟩
  · intro x
    by_cases X:‖x‖<R
    · change |normActualHarmonicExteriorCoefficient χ f R x|≤_
      rw [norm_actual_harmonic_exterior_cut_inner χ f R Rp Plateau x X.le,abs_zero]
      exact mul_nonneg C0 (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _) 
    · have Rr : R≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith only [le_of_not_gt X]
      have RX : R₀<‖x‖ := R₀R.trans_le (le_of_not_gt X)
      have V : |1-χ (R⁻¹ • x)|≤1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (χV _).2)]
        linarith only [(χV (R⁻¹ • x)).1]
      have E : A*normHarmonicRadius x^(-p-b)≤A*R^(-b)*normHarmonicRadius x^(-p) := by
        rw [sub_eq_add_neg,Real.rpow_add (norm_harmonic_radius_positive x)]
        calc
          _=A*normHarmonicRadius x^(-b)*normHarmonicRadius x^(-p) := by ring
          _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos Rp Rr (neg_nonpos.mpr b0)) A0)
            (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _)
      calc
        |u x|=|1-χ (R⁻¹ • x)| *|f x| := abs_mul _ _
        _≤|f x| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right V (abs_nonneg (f x))
        _≤A*R^(-b)*normHarmonicRadius x^(-p) := (FV x RX).trans E
        _≤_ := by
          unfold C
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by nlinarith only [A0,B0,mul_nonneg A0 B0])
              (Real.rpow_nonneg Rp.le _)) (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _)
  · intro x
    by_cases X:‖x‖<R
    · have O : IsOpen {y:SpaceModel|‖y‖<R} := isOpen_lt continuous_norm continuous_const
      have E : u =ᶠ[𝓝 x] (fun _ :SpaceModel=>0) :=
        (show ∀ᶠ y in 𝓝 x,‖y‖<R from O.mem_nhds X).mono
          (fun y Y=>norm_actual_harmonic_exterior_cut_inner χ f R Rp Plateau y Y.le)
      rw [E.fderiv_eq]
      simpa using mul_nonneg C0 (Real.rpow_nonneg (norm_harmonic_radius_positive x).le (-p-1))
    · have RX : R₀<‖x‖ := R₀R.trans_le (le_of_not_gt X)
      have Rr : R≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith only [le_of_not_gt X]
      have r0 := norm_harmonic_radius_positive x
      have W : normHarmonicRadius x^(-b)≤R^(-b) :=
        Real.rpow_le_rpow_of_nonpos Rp Rr (neg_nonpos.mpr b0)
      have S : normHarmonicRadius x^(-p-b-1)=
          normHarmonicRadius x^(-b)*normHarmonicRadius x^(-p-1) := by
        rw [show -p-b-1= -b+(-p-1) by ring,Real.rpow_add r0]
      by_cases Q:2*R<‖x‖
      · have O : IsOpen {y:SpaceModel|2*R<‖y‖} := isOpen_lt continuous_const continuous_norm
        have E : u =ᶠ[𝓝 x] f :=
          (show ∀ᶠ y in 𝓝 x,2*R<‖y‖ from O.mem_nhds Q).mono
            (fun y Y=>norm_actual_harmonic_exterior_cut_same χ f R Rp Dark y Y)
        rw [E.fderiv_eq]
        refine (FD x RX).trans ?_
        rw [S]
        calc
          _≤A*(R^(-b)*normHarmonicRadius x^(-p-1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right W (Real.rpow_nonneg r0.le _)) A0
          _≤_ := by
            unfold C
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by nlinarith only [A0,B0,mul_nonneg A0 B0]) (Real.rpow_nonneg Rp.le _))
                (Real.rpow_nonneg r0.le _)
      · let L : SpaceModel→L[ℝ]SpaceModel:=R⁻¹ • ContinuousLinearMap.id ℝ SpaceModel
        let ψ:=fun y:SpaceModel=>1-χ (L y)
        have O : IsOpen {y:SpaceModel|R₀<‖y‖} := isOpen_lt continuous_const continuous_norm
        have fD : DifferentiableAt ℝ f x := ((F x RX).contDiffAt (O.mem_nhds RX)).differentiableAt (by simp)
        have χd : DifferentiableAt ℝ χ (L x) := χS.differentiable (by simp) _
        have ψD : HasFDerivAt ψ (- (fderiv ℝ χ (L x)).comp L) x := by
          have J := (hasFDerivAt_const (c:=(1:ℝ)) x).sub (χd.hasFDerivAt.comp x L.hasFDerivAt)
          change HasFDerivAt ((fun _:SpaceModel=>1)-χ ∘ L) _ x
          simpa only [zero_sub] using J
        have D : ‖fderiv ℝ ψ x‖≤B*R⁻¹ := by
          rw [ψD.fderiv,norm_neg]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have Ld : ‖L‖≤R⁻¹ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr Rp.le) (fun y=>?_ )
            change ‖R⁻¹ • y‖≤R⁻¹*‖y‖
            rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr Rp.le)]
          exact mul_le_mul (χD _) Ld (norm_nonneg _) B0
        have V : |ψ x|≤1 := by
          unfold ψ
          rw [abs_of_nonneg (sub_nonneg.mpr (χV _).2)]
          linarith only [(χV (L x)).1]
        have Ux : HasFDerivAt u (f x • fderiv ℝ ψ x+ψ x • fderiv ℝ f x) x := by
          change HasFDerivAt (ψ*f) _ x
          rw [ψD.fderiv,add_comm]
          exact ψD.mul fD.hasFDerivAt
        have J : R⁻¹≤3*(normHarmonicRadius x)⁻¹ := by
          rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ Rp r0]
          unfold normHarmonicRadius
          linarith only [R1,le_of_not_gt Q]
        have P : (B*R⁻¹)*(A*normHarmonicRadius x^(-p-b))≤
            (3*B)*A*R^(-b)*normHarmonicRadius x^(-p-1) := by
          rw [show -p-b= -b+(-p) by ring,Real.rpow_add r0]
          calc
            _≤(B*(3*(normHarmonicRadius x)⁻¹))*(A*(R^(-b)*normHarmonicRadius x^(-p))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left J B0)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right W (Real.rpow_nonneg r0.le _)) A0)
                (by positivity) (by positivity)
            _=_ := by
              rw [show -p-1= -p+(-1) by ring,Real.rpow_add r0,Real.rpow_neg_one]
              ring
        calc
          ‖fderiv ℝ u x‖≤|f x| *‖fderiv ℝ ψ x‖+|ψ x| *‖fderiv ℝ f x‖ := by
            rw [Ux.fderiv]
            simpa only [norm_smul,Real.norm_eq_abs] using
              norm_add_le (f x • fderiv ℝ ψ x) (ψ x • fderiv ℝ f x)
          _≤(B*R⁻¹)*(A*normHarmonicRadius x^(-p-b))+A*normHarmonicRadius x^(-p-b-1) := by
            apply add_le_add
            · rw [mul_comm (|f x|)]
              exact mul_le_mul D (FV x RX) (abs_nonneg _) (by positivity)
            · exact (show |ψ x| *‖fderiv ℝ f x‖≤1*‖fderiv ℝ f x‖ from
                mul_le_mul_of_nonneg_right V (norm_nonneg _)).trans (by rw [one_mul];exact FD x RX)
          _≤_ := by
            rw [S]
            have E := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right W (Real.rpow_nonneg r0.le (-p-1))) A0
            exact (add_le_add P E).trans_eq (by unfold C;ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_exterior_cut_same
#print axioms EMClassification.norm_actual_harmonic_exterior_cut_inner
#print axioms EMClassification.norm_actual_harmonic_exterior_cut_same_smooth
#print axioms EMClassification.norm_actual_harmonic_exterior_cut_true_C1_price
