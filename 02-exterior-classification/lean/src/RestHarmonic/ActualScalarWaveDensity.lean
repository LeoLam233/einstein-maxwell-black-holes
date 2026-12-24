import integration_tod3.RestActualHarmonicDensityBridge
import integration_tod3.StationaryActualCoordinateEM
import TOD2_NORM_ACTUAL_HARMONIC_WAVE_FROM_STATIONARY_BLOCK_R5

/-! The literal densitized wave operator used by the harmonic
solver is the contraction of the true covariant Hessian. This
provides a scalar geometric route to transporting the solved
coordinate equations across their actual inverse written map. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 ChartCovariance StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restWrittenScalarCovariantHessian (g : Cov2) (u : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (a b : Ix4) : ℝ :=
  chartPartial (fun y=>chartPartial u y b) x a-
    ∑ k : Ix4,christoffel g x k a b*chartPartial u x k

theorem rest_actual_trace_Christoffel_is_inverse_harmonic_lower
    (g : Cov2) (x : SpaceTimeModel) (k : Ix4) :
    (∑ a : Ix4,∑ b : Ix4,((g x)⁻¹) a b*christoffel g x k a b)=
      (((g x)⁻¹).mulVec (restWrittenHarmonicLower g x)) k := by
  let Q : Matrix Ix4 Ix4 ℝ := (g x)⁻¹
  let P := matrixChartPartial g x
  have E (a b : Ix4) : christoffel g x k a b=
      ∑ c : Ix4,Q k c*restLowerFirstJet P c a b := by
    change (∑ c : Ix4,Q k c*(P a c b+P b c a-P c a b))/2=_
    rw [div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun c _=>by unfold restLowerFirstJet; ring)
  change (∑ a : Ix4,∑ b : Ix4,Q a b*christoffel g x k a b)=_
  calc
    _ = ∑ a : Ix4,∑ b : Ix4,∑ c : Ix4,Q a b*(Q k c*restLowerFirstJet P c a b) := by
      simp_rw [E,Finset.mul_sum]
    _ = ∑ a : Ix4,∑ c : Ix4,∑ b : Ix4,Q a b*(Q k c*restLowerFirstJet P c a b) :=
      Finset.sum_congr rfl (fun a _=>Finset.sum_comm)
    _ = ∑ c : Ix4,∑ a : Ix4,∑ b : Ix4,Q a b*(Q k c*restLowerFirstJet P c a b) := Finset.sum_comm
    _ = _ := by
      change _=∑ c : Ix4,Q k c*(∑ a : Ix4,∑ b : Ix4,Q a b*restLowerFirstJet P c a b)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _=>Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring)))


theorem rest_actual_written_density_times_covariant_hessian
    (g : Cov2) (u : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (Ω : Set SpaceTimeModel) (O : IsOpen Ω) (hx : x∈Ω)
    (hg : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω)
    (hSym : ∀ y,(g y).transpose=g y) (hd : ∀ y∈Ω,(g y).det<0)
    (uS : ContDiffAt ℝ ∞ u x) :
    normOriginalActualWrittenWave g u x=
      ∑ a : Ix4,∑ b : Ix4,((g x)⁻¹) a b*restWrittenScalarCovariantHessian g u x a b := by
  let D := chartVolumeDensity g x
  let Q : Matrix Ix4 Ix4 ℝ := (g x)⁻¹
  let U := fun b=>chartPartial u x b
  let H := fun a b=>chartPartial (fun y=>chartPartial u y b) x a
  have hxN := O.mem_nhds hx
  have gS (a b : Ix4) : ContDiffAt ℝ ∞ (fun y=>g y a b) x := (hg a b x hx).contDiffAt hxN
  have DX : (g x).det<0 := hd x hx
  have D0 : D≠0 := (Real.sqrt_pos.2 (abs_pos.mpr DX.ne)).ne'
  have det := (actualMatrix_det_contDiffOn Ω g hg).contDiffAt hxN
  have d1 (a b : Ix4) : DifferentiableAt ℝ (fun y=>originalHarmonicDensityInverse g y a b) x := by
    have ρ : chartVolumeDensity g=ᶠ[𝓝 x](fun y=>Real.sqrt (-(g y).det)) :=
      (O.eventually_mem hx).mono (fun y hy=>by unfold chartVolumeDensity; rw [abs_of_neg (hd y hy)])
    have q := (actualMatrix_inverse_coefficient_contDiffOn Ω g hg
      (fun y hy=>(hd y hy).ne) a b x hx).contDiffAt hxN
    have root := (det.neg.sqrt (neg_ne_zero.mpr DX.ne)).differentiableAt (by simp)
    exact (root.congr_of_eventuallyEq ρ).mul (q.differentiableAt (by simp))
  have d2 (b : Ix4) : DifferentiableAt ℝ (fun y=>chartPartial u y b) x :=
    (((uS.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const) :
    ContDiffAt ℝ 1 (fun y=>chartPartial u y b) x).differentiableAt (by norm_num)
  have E (a : Ix4) :
      chartPartial (fun y=>∑ b : Ix4,originalHarmonicDensityInverse g y a b*chartPartial u y b) x a=
        (∑ b : Ix4,chartPartial (fun y=>originalHarmonicDensityInverse g y a b) x a*U b)+
        (∑ b : Ix4,(D*Q a b)*H a b) := by
    rw [actual_partial_fun_sum (fun b y=>originalHarmonicDensityInverse g y a b*chartPartial u y b)
      x a (fun b=>(d1 a b).mul (d2 b))]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _=>?_ )
    have J := ((d1 a b).hasFDerivAt.mul (d2 b).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>originalHarmonicDensityInverse g y a b*chartPartial u y b) x=_ at J
    change (fderiv ℝ (fun y=>originalHarmonicDensityInverse g y a b*chartPartial u y b) x) (eAxis a)=_
    rw [J]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change (D*Q a b)*H a b+U b*chartPartial (fun y=>originalHarmonicDensityInverse g y a b) x a=_
    ring
  have A :
      (∑ a : Ix4,∑ b : Ix4,chartPartial (fun y=>originalHarmonicDensityInverse g y a b) x a*U b)=
        ∑ b : Ix4,(-D*(∑ a : Ix4,∑ j : Ix4,Q a j*christoffel g x b a j))*U b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _=>?_ )
    rw [←Finset.sum_mul,rest_actual_density_divergence_reads_same_harmonic_lower g x gS hSym DX,
      rest_actual_trace_Christoffel_is_inverse_harmonic_lower]
  unfold normOriginalActualWrittenWave
  simp_rw [E]
  rw [Finset.sum_add_distrib,A]
  have B :
      (∑ b : Ix4,(-D*(∑ a : Ix4,∑ j : Ix4,Q a j*christoffel g x b a j))*U b)=
        -D*(∑ a : Ix4,∑ b : Ix4,Q a b*(∑ k : Ix4,christoffel g x k a b*U k)) := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _=>?_ )
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _=>Finset.sum_congr rfl (fun k _=>by ring))
  have C :
      (∑ a : Ix4,∑ b : Ix4,(D*Q a b)*H a b)=D*(∑ a : Ix4,∑ b : Ix4,Q a b*H a b) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  rw [B,C]
  change D⁻¹*(-D*(∑ a : Ix4,∑ b : Ix4,Q a b*(∑ k : Ix4,christoffel g x k a b*U k))+
    D*(∑ a : Ix4,∑ b : Ix4,Q a b*H a b))=
    ∑ a : Ix4,∑ b : Ix4,Q a b*(H a b-∑ k : Ix4,christoffel g x k a b*U k)
  simp only [mul_sub,Finset.sum_sub_distrib]
  field_simp [D0]
  ring

#print axioms rest_actual_trace_Christoffel_is_inverse_harmonic_lower
#print axioms rest_actual_written_density_times_covariant_hessian
end
end EMClassification.Tod3.RestHarmonic
