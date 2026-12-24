import integration_tod3.RestActualHarmonicRicciAlgebra
import integration_tod3.StationaryActualConnectionShapeJets

/-! All jets in the harmonic Ricci reduction are derivatives of
the same written Lorentz metric. The nonlinear products carry
one derivative in each factor; no metric or Christoffel gauge data
are introduced independently. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set StationaryRicci
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false

def restWrittenMetricFirst (g : Cov2) (x : SpaceTimeModel) (d i j : Ix4) : ℝ :=
  chartPartial (fun y=>g y i j) x d

def restWrittenMetricSecond (g : Cov2) (x : SpaceTimeModel) : RestMetricDD :=
  fun a b i j=>chartPartial (fun y=>restWrittenMetricFirst g y b i j) x a

def restWrittenMetricInv (g : Cov2) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  ((g x)⁻¹) i j

def restWrittenInverseFirst (g : Cov2) (x : SpaceTimeModel) (d i j : Ix4) : ℝ :=
  chartPartial (fun y=>restWrittenMetricInv g y i j) x d

def restWrittenLowerGamma (g : Cov2) (x : SpaceTimeModel) (k i j : Ix4) : ℝ :=
  (1/2:ℝ)*(restWrittenMetricFirst g x i k j+restWrittenMetricFirst g x j k i-
    restWrittenMetricFirst g x k i j)

theorem rest_written_inverse_symmetric (g : Cov2) (x : SpaceTimeModel)
    (hg : (g x).transpose=g x) (a b : Ix4) :
    restWrittenMetricInv g x a b=restWrittenMetricInv g x b a := by
  have H : ((g x)⁻¹).transpose=(g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv,hg]
  exact (congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) H).symm

theorem rest_actual_written_second_derivatives_commute
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x) (a b i j : Ix4) :
    restWrittenMetricSecond g x a b i j=restWrittenMetricSecond g x b a i j := by
  unfold restWrittenMetricSecond restWrittenMetricFirst
  let f := fun y=>g y i j
  have H := actual_partial_scalarOne f x (hg i j) a b
  have J := actual_partial_scalarOne f x (hg i j) b a
  change HasFDerivAt (fun y=>chartPartial f y b) _ x at H
  change HasFDerivAt (fun y=>chartPartial f y a) _ x at J
  change fderiv ℝ (fun y=>chartPartial f y b) x (eAxis a)=
    fderiv ℝ (fun y=>chartPartial f y a) x (eAxis b)
  rw [H.fderiv,J.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
    using (hg i j).isSymmSndFDerivAt (by norm_num) (eAxis a) (eAxis b)

theorem rest_actual_written_second_preserves_metric_symmetry
    (g : Cov2) (x : SpaceTimeModel) (hg : ∀y,(g y).transpose=g y) (a b i j : Ix4) :
    restWrittenMetricSecond g x a b i j=restWrittenMetricSecond g x a b j i := by
  have H : (fun y=>g y i j)=(fun y=>g y j i) :=
    funext (fun y=>(congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) (hg y)).symm)
  unfold restWrittenMetricSecond restWrittenMetricFirst
  rw [H]

theorem rest_actual_written_metric_first_differentiable
    (g : Cov2) (x : SpaceTimeModel) (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (a i j : Ix4) : DifferentiableAt ℝ (fun y=>restWrittenMetricFirst g y a i j) x :=
  (actual_partial_scalarOne (fun y=>g y i j) x (hg i j) a a).differentiableAt

theorem rest_actual_lower_Gamma_differentiable
    (g : Cov2) (x : SpaceTimeModel) (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (k i j : Ix4) : DifferentiableAt ℝ (fun y=>restWrittenLowerGamma g y k i j) x := by
  let h := rest_actual_written_metric_first_differentiable g x hg
  exact (((h i k j).add (h j k i)).sub (h k i j)).const_mul _

theorem rest_actual_lower_Gamma_derivative
    (g : Cov2) (x : SpaceTimeModel) (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (d k i j : Ix4) :
    chartPartial (fun y=>restWrittenLowerGamma g y k i j) x d=
      restLowerChristoffelDD (restWrittenMetricSecond g x) d k i j := by
  let f (a i j : Ix4) := fun y=>restWrittenMetricFirst g y a i j
  have h (a i j : Ix4) := rest_actual_written_metric_first_differentiable g x hg a i j
  change chartPartial (fun y=>(1/2:ℝ)*(f i k j y+f j k i y-f k i j y)) x d=_
  have ha : DifferentiableAt ℝ (fun y=>f i k j y+f j k i y) x := (h i k j).add (h j k i)
  have hb : DifferentiableAt ℝ (fun y=>f i k j y+f j k i y-f k i j y) x := ha.sub (h k i j)
  rw [actual_partial_const_mul (1/2) (fun y=>f i k j y+f j k i y-f k i j y) x d hb,
    actual_partial_sub (fun y=>f i k j y+f j k i y) (f k i j) x d ha (h k i j),
    actual_written_partial_add (f i k j) (f j k i) x d (h i k j) (h j k i)]
  rfl

theorem rest_actual_raised_Gamma (g : Cov2) (x : SpaceTimeModel) (a i j : Ix4) :
    christoffel g x a i j=∑ k,restWrittenMetricInv g x a k*restWrittenLowerGamma g x k i j := by
  unfold christoffel restWrittenLowerGamma restWrittenMetricInv restWrittenMetricFirst
  rw [div_eq_mul_inv,mul_comm]
  norm_num only [one_div]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _=>by ring)

theorem rest_actual_Christoffel_Gamma_derivative
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (hQ : ∀ a b,DifferentiableAt ℝ (fun y=>restWrittenMetricInv g y a b) x)
    (d a i j : Ix4) :
    chartPartial (fun y=>christoffel g y a i j) x d=
      ∑ k,(restWrittenInverseFirst g x d a k*restWrittenLowerGamma g x k i j+
        restWrittenMetricInv g x a k*restLowerChristoffelDD (restWrittenMetricSecond g x) d k i j) := by
  simp_rw [rest_actual_raised_Gamma]
  let v (k : Ix4) := fun y=>restWrittenMetricInv g y a k*restWrittenLowerGamma g y k i j
  have hv (k : Ix4) : DifferentiableAt ℝ (v k) x :=
    (hQ a k).mul (rest_actual_lower_Gamma_differentiable g x hg k i j)
  change chartPartial (fun y=>∑ k : Ix4,v k y) x d=_
  rw [actual_partial_fun_sum v x d hv]
  refine Finset.sum_congr rfl (fun k _=>?_ )
  dsimp only [v]
  rw [actual_written_partial_mul (fun y=>restWrittenMetricInv g y a k)
    (fun y=>restWrittenLowerGamma g y k i j) x d (hQ a k)
    (rest_actual_lower_Gamma_differentiable g x hg k i j),
    rest_actual_lower_Gamma_derivative g x hg d k i j]
  rfl

def restWrittenHarmonicLower (g : Cov2) (x : SpaceTimeModel) (j : Ix4) : ℝ :=
  restHarmonicContract (restWrittenMetricInv g x) (fun a k=>restWrittenLowerGamma g x j a k)

def restWrittenHarmonicProduct (g : Cov2) (x : SpaceTimeModel) (d j : Ix4) : ℝ :=
  restHarmonicContract (restWrittenInverseFirst g x d) (fun a k=>restWrittenLowerGamma g x j a k)

def restWrittenNonprincipalRicci (g : Cov2) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  (∑ a : Ix4,∑ k : Ix4,(restWrittenInverseFirst g x a a k*restWrittenLowerGamma g x k i j-
    restWrittenInverseFirst g x j a k*restWrittenLowerGamma g x k i a))+
  ∑ a : Ix4,∑ k : Ix4,(christoffel g x a a k*christoffel g x k i j-
    christoffel g x a j k*christoffel g x k i a)

theorem rest_actual_written_harmonic_lower_derivative
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (hQ : ∀ a b,DifferentiableAt ℝ (fun y=>restWrittenMetricInv g y a b) x)
    (d j : Ix4) :
    chartPartial (fun y=>restWrittenHarmonicLower g y j) x d=
      restWrittenHarmonicProduct g x d j+
      restHarmonicDerivative (restWrittenMetricInv g x) (restWrittenMetricSecond g x) d j := by
  unfold restWrittenHarmonicLower restWrittenHarmonicProduct restHarmonicDerivative restHarmonicContract
  let v (a k : Ix4) := fun y=>restWrittenMetricInv g y a k*restWrittenLowerGamma g y j a k
  let w (a : Ix4) := fun y=>∑ k : Ix4,v a k y
  have P (a k : Ix4) : DifferentiableAt ℝ (v a k) x :=
    (hQ a k).mul (rest_actual_lower_Gamma_differentiable g x hg j a k)
  have Q (a : Ix4) : DifferentiableAt ℝ (w a) x := DifferentiableAt.fun_sum (fun k _=>P a k)
  have G (a : Ix4) : chartPartial (w a) x d=∑ k : Ix4,chartPartial (v a k) x d :=
    actual_partial_fun_sum (v a) x d (P a)
  have L (a k : Ix4) : chartPartial (v a k) x d=
      restWrittenInverseFirst g x d a k*restWrittenLowerGamma g x j a k+
      restWrittenMetricInv g x a k*restLowerChristoffelDD (restWrittenMetricSecond g x) d j a k := by
    unfold v
    rw [actual_written_partial_mul (fun y=>restWrittenMetricInv g y a k)
      (fun y=>restWrittenLowerGamma g y j a k) x d (hQ a k)
      (rest_actual_lower_Gamma_differentiable g x hg j a k),
      rest_actual_lower_Gamma_derivative g x hg d j a k]
    rfl
  change chartPartial (fun y=>∑ a : Ix4,w a y) x d=_
  rw [actual_partial_fun_sum w x d Q]
  simp_rw [G,L]
  simp only [Finset.sum_add_distrib]

theorem rest_actual_written_Ricci_before_harmonic_germ
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (hQ : ∀ a b,DifferentiableAt ℝ (fun y=>restWrittenMetricInv g y a b) x) (i j : Ix4) :
    ricci g x i j=restRicciPrincipal (restWrittenMetricInv g x) (restWrittenMetricSecond g x) i j+
      restWrittenNonprincipalRicci g x i j := by
  unfold ricci restRicciPrincipal restWrittenNonprincipalRicci restHarmonicContract
  simp_rw [rest_actual_Christoffel_Gamma_derivative g x hg hQ]
  simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem rest_actual_written_harmonic_Einstein_principal
    (g F : Cov2) (x : SpaceTimeModel) (i j : Ix4)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (hQ : ∀ a b,DifferentiableAt ℝ (fun y=>restWrittenMetricInv g y a b) x)
    (hs : ∀ y,(g y).transpose=g y)
    (harmonic : ∀ᶠ y in 𝓝 x,∀ j,restWrittenHarmonicLower g y j=0)
    (he : EinsteinMaxwellAt g F x) :
    restHarmonicContract (restWrittenMetricInv g x) (fun a k=>restWrittenMetricSecond g x a k i j)=
      2*restWrittenNonprincipalRicci g x i j-
      restWrittenHarmonicProduct g x i j-restWrittenHarmonicProduct g x j i-4*emStress g F x i j := by
  let Q := restWrittenMetricInv g x
  let E := restWrittenMetricSecond g x
  have Ri := rest_actual_written_Ricci_before_harmonic_germ g x hg hQ i j
  rw [restRicci_principal_cancel_same_Lorentz_inverse _ _ i j
    (rest_written_inverse_symmetric g x (hs x))
    (rest_actual_written_second_derivatives_commute g x hg)
    (rest_actual_written_second_preserves_metric_symmetry g x hs)] at Ri
  have hh (a b : Ix4) : restHarmonicDerivative Q E a b= -restWrittenHarmonicProduct g x a b := by
    have P := rest_actual_written_harmonic_lower_derivative g x hg hQ a b
    have G : (fun y=>restWrittenHarmonicLower g y b)=ᶠ[𝓝 x] (fun _=>0) :=
      harmonic.mono (fun y h=>h b)
    have E0 : chartPartial (fun y=>restWrittenHarmonicLower g y b) x a=0 := by
      unfold chartPartial
      rw [G.fderiv_eq]
      simp
    change chartPartial (fun y=>restWrittenHarmonicLower g y b) x a=
      restWrittenHarmonicProduct g x a b+restHarmonicDerivative Q E a b at P
    linarith only [E0,P]
  change ricci g x i j= -(1/2:ℝ)*restHarmonicContract Q (fun a k=>E a k i j)+
      (1/2:ℝ)*(restHarmonicDerivative Q E i j+restHarmonicDerivative Q E j i)+
      restWrittenNonprincipalRicci g x i j at Ri
  rw [hh i j,hh j i,he.1 i j] at Ri
  change restHarmonicContract Q (fun a k=>E a k i j)=_
  linarith only [Ri]

#print axioms rest_actual_written_second_derivatives_commute
#print axioms rest_actual_Christoffel_Gamma_derivative
#print axioms rest_actual_written_harmonic_Einstein_principal
end
end EMClassification.Tod3.RestHarmonic
