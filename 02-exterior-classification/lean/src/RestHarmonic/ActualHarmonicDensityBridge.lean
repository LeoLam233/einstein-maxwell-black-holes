import integration_tod3.RestActualWrittenHarmonicEinstein
import TOD2_NORM_ACTUAL_HARMONIC_DENSITIZED_INVERSE_DERIVATIVE_R2

/-! The two uses of the original harmonic coordinates coincide.
The lower contracted-Christoffel germ is the same physical
densitized inverse divergence, with the Lorentz inverse and
the same volume orientation unchanged. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restLowerFirstJet (P : Ix4→Matrix Ix4 Ix4 ℝ) (j a k : Ix4) : ℝ :=
  (1/2:ℝ)*(P a j k+P k j a-P j a k)

theorem rest_lower_first_jet_trace_expand
    (Q : Matrix Ix4 Ix4 ℝ) (P : Ix4→Matrix Ix4 Ix4 ℝ)
    (hQ : ∀ i j,Q i j=Q j i) (hP : ∀d i j,P d i j=P d j i) (j : Ix4) :
    restHarmonicContract Q (fun a k=>restLowerFirstJet P j a k)=
      restHarmonicContract Q (fun a k=>P a k j)-(1/2:ℝ)*restHarmonicContract Q (P j) := by
  let q : Ix4→Ix4→ℝ := fun a k=>Q a k
  let p : Ix4→Ix4→Ix4→ℝ := fun d a k=>P d a k
  change restHarmonicContract q (fun a k=>(1/2:ℝ)*(p a j k+p k j a-p j a k))=
    restHarmonicContract q (fun a k=>p a k j)-(1/2:ℝ)*restHarmonicContract q (fun a k=>p j a k)
  rw [restHarmonicContract_scale,restHarmonicContract_sub,restHarmonicContract_add,
    restHarmonicContract_flip q (fun a k=>p a j k) hQ]
  have E : (fun a k=>p a j k)=(fun a k=>p a k j) := funext (fun a=>funext (fun k=>hP a j k))
  rw [E]
  ring

theorem rest_density_divergence_jet_same_lower_harmonic
    (Q : Matrix Ix4 Ix4 ℝ) (P : Ix4→Matrix Ix4 Ix4 ℝ) (D : ℝ)
    (hQ : ∀ i j,Q i j=Q j i) (hP : ∀d i j,P d i j=P d j i) (j : Ix4) :
    (∑ i : Ix4,((D*(∑ a : Ix4,(Q*P i) a a)/2)*Q i j-D*(Q*P i*Q) i j))=
      -D*(∑ k : Ix4,Q j k*restHarmonicContract Q (fun a b=>restLowerFirstJet P k a b)) := by
  have a1 : (∑ i : Ix4,(D*(∑ a : Ix4,(Q*P i) a a)/2)*Q i j)=
      D*(∑ i : Ix4,Q j i*((1/2:ℝ)*restHarmonicContract Q (P i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    have e : (∑ a : Ix4,(Q*P i) a a)=restHarmonicContract Q (P i) := by
      unfold restHarmonicContract
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by rw [hP i b a]))
    rw [e,hQ i j]
    ring
  have a2 : (∑ i : Ix4,(Q*P i*Q) i j)=
      ∑ k : Ix4,Q j k*restHarmonicContract Q (fun a b=>P a b k) := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _=>?_ )
    unfold restHarmonicContract
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _=>?_ )
    rw [hQ k j,mul_comm]
  rw [Finset.sum_sub_distrib,a1,←Finset.mul_sum,a2]
  simp_rw [rest_lower_first_jet_trace_expand Q P hQ hP]
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

theorem rest_actual_density_divergence_reads_same_harmonic_lower
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ ∞ (fun y=>g y i j) x)
    (hs : ∀ y,(g y).transpose=g y) (hd : (g x).det<0) (j : Ix4) :
    (∑ i : Ix4,chartPartial (fun y=>originalHarmonicDensityInverse g y i j) x i)=
      -chartVolumeDensity g x*(((g x)⁻¹).mulVec (restWrittenHarmonicLower g x)) j := by
  let Q : Matrix Ix4 Ix4 ℝ := (g x)⁻¹
  let P := fun d=>matrixChartPartial g x d
  let D := chartVolumeDensity g x
  have hQ : ∀ i j,Q i j=Q j i := rest_written_inverse_symmetric g x (hs x)
  have hP (d i j : Ix4) : P d i j=P d j i := by
    change chartPartial (fun y=>g y i j) x d=chartPartial (fun y=>g y j i) x d
    have E : (fun y=>g y i j)=(fun y=>g y j i) := funext (fun y=>
      (congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) (hs y)).symm)
    rw [E]
  calc
    _=∑ i : Ix4,((D*(∑ a : Ix4,(Q*P i) a a)/2)*Q i j-D*(Q*P i*Q) i j) :=
      Finset.sum_congr rfl (fun i _=>original_harmonic_density_inverse_actual_derivative g x i i j hg hd)
    _= -D*(∑ k : Ix4,Q j k*restHarmonicContract Q (fun a b=>restLowerFirstJet P k a b)) :=
      rest_density_divergence_jet_same_lower_harmonic Q P D hQ hP j
    _=_ := rfl

theorem rest_actual_harmonic_lower_from_same_density
    (g : Cov2) (x : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ ∞ (fun y=>g y i j) x)
    (hs : ∀ y,(g y).transpose=g y) (hd : (g x).det<0)
    (hdiv : ∀ j,(∑ i : Ix4,chartPartial (fun y=>originalHarmonicDensityInverse g y i j) x i)=0) :
    ∀ j,restWrittenHarmonicLower g x j=0 := by
  let Q : Matrix Ix4 Ix4 ℝ := (g x)⁻¹
  let D := chartVolumeDensity g x
  let H := restWrittenHarmonicLower g x
  have d0 : 0<D := by
    unfold D chartVolumeDensity
    exact Real.sqrt_pos.2 (abs_pos.mpr hd.ne)
  have V : Q.mulVec H=0 := by
    funext j
    have E := rest_actual_density_divergence_reads_same_harmonic_lower g x hg hs hd j
    rw [hdiv j] at E
    change (0:ℝ)= -D*(Q.mulVec H) j at E
    exact (mul_eq_zero.mp E.symm).resolve_left (neg_ne_zero.mpr d0.ne')
  have E := congrArg (fun v=> (g x).mulVec v) V
  have N : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hd.ne
  have Q0 : g x*Q=1 := Matrix.mul_nonsing_inv _ N
  rw [Matrix.mulVec_mulVec,Q0,Matrix.one_mulVec,Matrix.mulVec_zero] at E
  exact fun j=>congrFun E j

theorem rest_actual_written_harmonic_Einstein_from_physical_density
    (g F : Cov2) (x : SpaceTimeModel) (i j : Ix4)
    (hg : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ ∞ (fun z=>g z i j) y)
    (hs : ∀ y,(g y).transpose=g y)
    (hd : ∀ᶠ y in 𝓝 x,(g y).det<0)
    (hdiv : ∀ᶠ y in 𝓝 x,∀ j,(∑ i : Ix4,chartPartial
      (fun z=>originalHarmonicDensityInverse g z i j) y i)=0)
    (he : EinsteinMaxwellAt g F x) :
    restHarmonicContract (restWrittenMetricInv g x) (fun a k=>restWrittenMetricSecond g x a k i j)=
      2*restWrittenNonprincipalRicci g x i j-
      restWrittenHarmonicProduct g x i j-restWrittenHarmonicProduct g x j i-4*emStress g F x i j := by
  have hgx := hg.self_of_nhds
  have Ng : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hd.self_of_nhds.ne)
  have hQ (a b : Ix4) : DifferentiableAt ℝ (fun y=>restWrittenMetricInv g y a b) x :=
    (ConverseGlue.converse_actual_full_matrix_inverse_smooth g x hgx Ng a b).differentiableAt (by simp)
  refine rest_actual_written_harmonic_Einstein_principal g F x i j
    (fun a b=>(hgx a b).of_le (by simp)) hQ hs ?_ he
  filter_upwards [hg,hd,hdiv] with y hgy hdy h0
  exact rest_actual_harmonic_lower_from_same_density g y hgy hs hdy h0

#print axioms rest_density_divergence_jet_same_lower_harmonic
#print axioms rest_actual_density_divergence_reads_same_harmonic_lower
#print axioms rest_actual_written_harmonic_Einstein_from_physical_density
end
end EMClassification.Tod3.RestHarmonic
