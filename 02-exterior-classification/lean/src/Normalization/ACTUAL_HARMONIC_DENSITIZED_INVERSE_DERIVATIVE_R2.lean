import NULL_AREA_CHART_VOLUME_LOG
import integration_tod3.StationaryActualCoordinateJets
import TOD2_REALIZATION_ORIGINAL_PHYSICAL_EQUATION_CONTINUITY_R4

/-! C30R L2853–L2857, before taking the original far-ray
limit. The true derivative of √|detg| g⁻¹ uses its own physical
Lorentz density and the actual inverse variation. -/
namespace EMClassification
open Set Filter Function
open Tod3.ChartCovariance Tod3.StationaryRicci ConverseGlue
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def originalHarmonicDensityInverse (g:Cov2) : Cov2 :=
  fun x i j=>chartVolumeDensity g x*((g x)⁻¹) i j

theorem original_chartVolume_trace_actual_derivative
    (g:Cov2) (x:SpaceTimeModel) (k:Ix4) (N:(g x).det<0)
    (G:∀ i j:Ix4,DifferentiableAt ℝ (fun y=>g y i j) x)
    (V:DifferentiableAt ℝ (chartVolumeDensity g) x) :
    chartPartial (chartVolumeDensity g) x k=
      chartVolumeDensity g x*(∑ i:Ix4,((g x)⁻¹*matrixChartPartial g x k) i i)/2 := by
  let q := fun r:ℝ=>x+r • eAxis k
  have q0 : q 0=x := by simp [q]
  have qD : HasDerivAt q (eAxis k) 0 := by
    simpa only [id_eq,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (eAxis k)).const_add x)
  let A := g ∘ q
  let P := matrixChartPartial g x k
  let T := ∑ i:Ix4,((g x)⁻¹*P) i i
  have A0 : (A 0).det<0 := by simpa only [A,comp_apply,q0] using N
  have D (i j:Ix4) : HasDerivAt (fun r=>A r i j) (P i j) 0 :=
    (G i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 qD q0.symm
  have J := det_deriv_actual_invertible (isUnit_iff_ne_zero.mpr A0.ne) D
  have J' : HasDerivAt (fun r=>(A r).det) ((A 0).det*T) 0 := by
    simpa only [T,A,comp_apply,q0] using J
  have W := volumeSqrtAbs_deriv J' A0 rfl
  have W' : HasDerivAt (fun t=>chartVolumeDensity g (q t))
      (chartVolumeDensity g x*T/2) 0 := by
    simpa only [chartVolumeDensity,A,comp_apply,q0] using W
  exact (V.hasFDerivAt.comp_hasDerivAt_of_eq 0 qD q0.symm).unique W'

theorem original_harmonic_density_inverse_actual_derivative
    (g:Cov2) (x:SpaceTimeModel) (k i j:Ix4)
    (G:∀ a b:Ix4,ContDiffAt ℝ ∞ (fun y=>g y a b) x)
    (N:(g x).det<0) :
    let Q:=(g x)⁻¹
    let P:=matrixChartPartial g x k
    let D:=chartVolumeDensity g x
    chartPartial (fun z=>originalHarmonicDensityInverse g z i j) x k=
      (D*(∑ a:Ix4,(Q*P) a a)/2)*Q i j-D*(Q*P*Q) i j := by
  let Q := (g x)⁻¹
  let P := matrixChartPartial g x k
  let D := chartVolumeDensity g x
  have U : IsUnit (g x).det := isUnit_iff_ne_zero.mpr N.ne
  have QA (a b:Ix4) : DifferentiableAt ℝ (fun y=>((g y)⁻¹) a b) x :=
    (converse_actual_full_matrix_inverse_smooth g x G U a b).differentiableAt (by simp)
  have GA (a b:Ix4) : DifferentiableAt ℝ (fun y=>g y a b) x := (G a b).differentiableAt (by simp)
  have detS := converse_actual_full_matrix_det_smooth g x G
  have NB : ∀ᶠ y in 𝓝 x,(g y).det<0 := detS.continuousAt (Iio_mem_nhds N)
  have Unear : ∀ᶠ y in 𝓝 x,IsUnit (g y).det := NB.mono fun _ hy=>isUnit_iff_ne_zero.mpr hy.ne
  have F : chartVolumeDensity g =ᶠ[𝓝 x] (fun z=>Real.sqrt (-(g z).det)) := NB.mono
    fun y hy=>by unfold chartVolumeDensity; rw [abs_of_neg hy]
  have V : DifferentiableAt ℝ (chartVolumeDensity g) x :=
    ((detS.neg.sqrt (neg_pos.mpr N).ne').differentiableAt (by simp)).congr_of_eventuallyEq F
  have inv := actual_matrixChartPartial_inv g x k GA QA Unear
  have slot := congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) inv
  change chartPartial (fun y=>((g y)⁻¹) i j) x k= -(Q*P*Q) i j at slot
  change chartPartial (fun z=>chartVolumeDensity g z*((g z)⁻¹) i j) x k=_
  rw [actual_written_partial_mul _ _ _ _ V (QA i j),
    original_chartVolume_trace_actual_derivative g x k N GA V,slot]
  ring

end
end EMClassification
#print axioms EMClassification.original_chartVolume_trace_actual_derivative
#print axioms EMClassification.original_harmonic_density_inverse_actual_derivative
