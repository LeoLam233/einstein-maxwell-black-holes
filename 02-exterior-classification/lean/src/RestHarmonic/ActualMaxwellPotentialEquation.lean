import integration_tod3.RestActualMaxwellLowerDivergence

/-! The original physical stationary scalar source. For either
real Maxwell form B=F or B=⋆F, if dφ=ι_T B in the genuine chart
with T=∂₀, the principal operator equals a connection times B.
The source is then identified with the original Komar contraction. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restWrittenScalarSecond (φ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (a b : Ix4) : ℝ :=
  chartPartial (fun y=>chartPartial φ y b) x a

def restWrittenPotentialSource (g B : Cov2) (x : SpaceTimeModel) : ℝ :=
  ∑ a : Ix4,∑ b : Ix4,∑ k : Ix4,
    restWrittenMetricInv g x a b*christoffel g x k a 0*B x k b

def restWrittenTimeExterior (g : Cov2) (x : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun a k=>restWrittenMetricFirst g x a 0 k-restWrittenMetricFirst g x k 0 a

theorem rest_actual_harmonic_upper_trace_reads_lower
    (g : Cov2) (x : SpaceTimeModel) (k : Ix4) :
    restHarmonicContract (restWrittenMetricInv g x) (fun a b=>christoffel g x k a b)=
      ∑ d : Ix4,restWrittenMetricInv g x k d*restWrittenHarmonicLower g x d := by
  unfold restWrittenHarmonicLower restHarmonicContract
  simp_rw [rest_actual_raised_Gamma,Finset.mul_sum]
  calc
    _=(∑ a : Ix4,∑ b : Ix4,∑ d : Ix4,
      restWrittenMetricInv g x k d*
        (restWrittenMetricInv g x a b*restWrittenLowerGamma g x d a b)) := by
      exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>
        Finset.sum_congr rfl (fun d _=>by ring)))
    _=(∑ a : Ix4,∑ d : Ix4,∑ b : Ix4,restWrittenMetricInv g x k d*
        (restWrittenMetricInv g x a b*restWrittenLowerGamma g x d a b)) :=
      Finset.sum_congr rfl (fun a _=>Finset.sum_comm)
    _=_ := Finset.sum_comm

theorem rest_actual_covariant_lower_first_slot
    (g B : Cov2) (x : SpaceTimeModel) (a b : Ix4) :
    chartPartial (fun y=>B y 0 b) x a=
      chartLowerTwoNabla g B x a 0 b+
      ∑ k : Ix4,(christoffel g x k a 0*B x k b+B x 0 k*christoffel g x k a b) := by
  unfold chartLowerTwoNabla
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,chartMatrixPartial,
    chartConnectionMatrix,norm_chartGamma_axes,Finset.sum_add_distrib]
  ring

theorem rest_actual_Maxwell_potential_harmonic_principal
    (g B : Cov2) (φ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hΦ : ∀ᶠ y in 𝓝 x,∀ b,chartPartial φ y b=B y 0 b)
    (hSk : ∀ᶠ y in 𝓝 x,∀ a b,B y a b= -B y b a)
    (hdiv : ∀ d,restLowerMaxwellTrace (g x)⁻¹ (chartLowerTwoNabla g B x) d=0)
    (hH : ∀ d,restWrittenHarmonicLower g x d=0) :
    restHarmonicContract (restWrittenMetricInv g x) (restWrittenScalarSecond φ x)=
      restWrittenPotentialSource g B x := by
  let Q := restWrittenMetricInv g x
  let A := chartLowerTwoNabla g B x
  have e (a b : Ix4) : restWrittenScalarSecond φ x a b=
      A a 0 b+∑ k : Ix4,(christoffel g x k a 0*B x k b+B x 0 k*christoffel g x k a b) := by
    have H : (fun y=>chartPartial φ y b)=ᶠ[𝓝 x] (fun y=>B y 0 b) :=
      hΦ.mono (fun y h=>h b)
    change fderiv ℝ (fun y=>chartPartial φ y b) x (eAxis a)=_
    rw [H.fderiv_eq]
    exact rest_actual_covariant_lower_first_slot g B x a b
  have div0 : (∑ a : Ix4,∑ b : Ix4,Q a b*A a 0 b)=0 := by
    have P (a b : Ix4) : A a 0 b= -A a b 0 :=
      rest_actual_two_covariant_derivative_skew g B x a hSk 0 b
    have Z := hdiv 0
    unfold restLowerMaxwellTrace at Z
    change (∑ a : Ix4,∑ b : Ix4,Q a b*A a b 0)=0 at Z
    calc
      _=∑ a : Ix4,∑ b : Ix4,-(Q a b*A a b 0) :=
        Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by rw [P,mul_neg]))
      _=0 := by simp only [Finset.sum_neg_distrib,Z,neg_zero]
  have gauge0 : (∑ a : Ix4,∑ b : Ix4,∑ k : Ix4,Q a b*B x 0 k*christoffel g x k a b)=0 := by
    calc
      _=(∑ a : Ix4,∑ k : Ix4,∑ b : Ix4,Q a b*B x 0 k*christoffel g x k a b) :=
        Finset.sum_congr rfl (fun a _=>Finset.sum_comm)
      _=(∑ k : Ix4,∑ a : Ix4,∑ b : Ix4,Q a b*B x 0 k*christoffel g x k a b) :=
        Finset.sum_comm
      _=(∑ k : Ix4,B x 0 k*restHarmonicContract Q (fun a b=>christoffel g x k a b)) := by
        simp only [restHarmonicContract,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring)))
      _=0 := by
        refine Finset.sum_eq_zero (fun k _=>?_ )
        have E : restHarmonicContract Q (fun a b=>christoffel g x k a b)=0 := by
          have L := rest_actual_harmonic_upper_trace_reads_lower g x k
          change restHarmonicContract Q (fun a b=>christoffel g x k a b)=_ at L
          rw [L]
          exact Finset.sum_eq_zero (fun d _=>by rw [hH,mul_zero])
        rw [E,mul_zero]
  unfold restHarmonicContract restWrittenPotentialSource
  simp only [e,mul_add,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]
  have D : (∑ a : Ix4,∑ b : Ix4,∑ k : Ix4,Q a b*(B x 0 k*christoffel g x k a b))=0 := by
    simpa only [mul_assoc] using gauge0
  rw [div0,D,zero_add,add_zero]

theorem rest_actual_stationary_Gamma_from_time_exterior
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ y,(g y).transpose=g y) (hT : ∀ i j,restWrittenMetricFirst g x 0 i j=0)
    (k a : Ix4) :
    christoffel g x k a 0=(1/2:ℝ)*∑ d : Ix4,
      restWrittenMetricInv g x k d*restWrittenTimeExterior g x a d := by
  have s (u d : Ix4) : restWrittenMetricFirst g x u d 0=restWrittenMetricFirst g x u 0 d := by
    unfold restWrittenMetricFirst
    rw [show (fun y=>g y d 0)=(fun y=>g y 0 d) from funext (fun y=>
      congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M 0 d) (hg y))]
  rw [rest_actual_raised_Gamma,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _=>?_ )
  unfold restWrittenLowerGamma restWrittenTimeExterior
  rw [s a d,s d a,hT,add_zero]
  ring

set_option maxHeartbeats 850000 in
theorem rest_actual_Maxwell_source_original_Komar
    (g B : Cov2) (x : SpaceTimeModel)
    (hg : ∀ y,(g y).transpose=g y) (hT : ∀ i j,restWrittenMetricFirst g x 0 i j=0)
    (hSk : ∀ i j,B x i j= -B x j i) :
    restWrittenPotentialSource g B x=
      -(1/2:ℝ)*∑ b : Ix4,∑ k : Ix4,raiseTwo g (restWrittenTimeExterior g) x b k*B x b k := by
  let Q := restWrittenMetricInv g x
  let A := restWrittenTimeExterior g x
  have hQ (a b : Ix4) : Q a b=Q b a := rest_written_inverse_symmetric g x (hg x) a b
  unfold restWrittenPotentialSource
  simp_rw [rest_actual_stationary_Gamma_from_time_exterior g x hg hT]
  calc
    _=(∑ b : Ix4,∑ a : Ix4,∑ k : Ix4,
      Q a b*((1/2:ℝ)*∑ d : Ix4,Q k d*A a d)*B x k b) := Finset.sum_comm
    _=(∑ b : Ix4,∑ k : Ix4,∑ a : Ix4,
      Q a b*((1/2:ℝ)*∑ d : Ix4,Q k d*A a d)*B x k b) := by
      refine Finset.sum_congr rfl (fun b _=>Finset.sum_comm)
    _=_ := by
      unfold raiseTwo
      change (∑ b : Ix4,∑ k : Ix4,∑ a : Ix4,
        Q a b*((1/2:ℝ)*∑ d : Ix4,Q k d*A a d)*B x k b)=
        -(1/2:ℝ)*∑ b : Ix4,∑ k : Ix4,
          (∑ a : Ix4,∑ d : Ix4,Q b a*Q k d*A a d)*B x b k
      simp only [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun k _=>
        Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun d _=>?_ ))))
      rw [hQ a b,hSk k b]
      ring

#print axioms rest_actual_harmonic_upper_trace_reads_lower
#print axioms rest_actual_Maxwell_potential_harmonic_principal
#print axioms rest_actual_Maxwell_source_original_Komar
end
end EMClassification.Tod3.RestHarmonic
