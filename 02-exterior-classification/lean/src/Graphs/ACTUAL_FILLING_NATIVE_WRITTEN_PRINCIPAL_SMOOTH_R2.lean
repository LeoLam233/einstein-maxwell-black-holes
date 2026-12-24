import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_MATRIX_PRICE_R2
import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_WEAK_PRODUCER_R3
import integration_tod3.SpinActualLocalSmoothVariationalScalar
import TOD4_GRAPH_ACTUAL_FILLING_SMOOTH_CORE_LINEAR_JET_R10

/-! The true fixed-volume graph current determines the written
divergence coefficient. Its reference density occurs once, its
induced inverse is not confused with the reference metric, and
ellipticity on actual compact chart buffers is uniform. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

def actualFillingNativeWrittenPrincipal
    (A H : ActualSpatialMetricAtlas B) (w : B→ℝ) (p : B)
    (y : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  (actualHorizontalChartDensity (A.metric p) y*w ((A.chart p).symm y)) • ((H.metric p y)⁻¹)

theorem actualFilling_native_written_principal_same_density_smooth
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w)
    (p : B) (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target) :
    ∀ i j,ContDiffOn ℝ ∞ (fun y=>actualFillingNativeWrittenPrincipal A H w p y i j)
      (A.chart p).target := by
  let e := A.chart p
  have dA : ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric p)) e.target :=
    (actualMatrix_det_contDiffOn e.target (A.metric p) (A.metricSmooth p)).sqrt
      (fun y hy=>(A.metricPositive p y hy).ne')
  have wC := actualFilling_written_scalar_smooth_on_same_chart e he w wS
  have hI : ∀ i j,ContDiffOn ℝ ∞ (fun y=>((H.metric p y)⁻¹) i j) e.target := by
    simpa only [HC] using actualMatrix_inverse_coefficient_contDiffOn (H.chart p).target
      (H.metric p) (H.metricSmooth p) (fun y hy=>(H.metricPositive p y hy).ne')
  intro i j
  exact (dA.mul wC).mul (hI i j)

theorem actualFilling_native_written_principal_positive_uniform_on_actual_buffer
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (p : B) (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (K : Set B) (Kc : IsCompact K) (Ks : K⊆(A.chart p).source)
    (ell : ∀ y∈(A.chart p).target,∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i)) :
    ∃ κ>0,∀ y∈(A.chart p) '' K,∀ v : Ix3→ℝ,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy
        (fun i j=>actualFillingNativeWrittenPrincipal A H w p y i j) v := by
  let e := A.chart p
  let T := e '' K
  let c := actualFillingNativeWrittenPrincipal A H w p
  have Tc : IsCompact T := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  have Tt : T⊆e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (Ks hx)
  have CT (i j : Ix3) : ContinuousOn (fun y=>c y i j) T :=
    ((actualFilling_native_written_principal_same_density_smooth A H HC w wS p he i j).mono Tt).continuousOn
  have eP (y : SpaceModel) (hy : y∈T) (v : SpaceModel) (vn : v≠0) :
      0<(∑ i : Ix3,∑ j : Ix3,c y i j*v j*v i) := by
    let ρ := actualHorizontalChartDensity (A.metric p) y*w (e.symm y)
    have ρ₀ : 0<ρ := mul_pos (Real.sqrt_pos.mpr (A.metricPositive p y (Tt hy))) (w₀ _)
    have E :
        (∑ i : Ix3,∑ j : Ix3,c y i j*v j*v i)=
          ρ*∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (ρ*((H.metric p y)⁻¹) i j)*v j*v i=_
      ring
    rw [E]
    exact mul_pos ρ₀ (ell y (Tt hy) v vn)
  obtain ⟨κ,κ₀,M,_,_,E⟩ := actualFilling_same_compact_buffer_uniform_ellipticity T Tc c CT eP
  refine ⟨κ,κ₀,?_⟩
  intro y hy v
  let V : SpaceModel := WithLp.toLp 2 v
  have N : ‖V‖^2=∑ i : Ix3,(v i)^2 := EuclideanSpace.real_norm_sq_eq V
  have h := E y hy V
  rw [N] at h
  change κ*(∑ i : Ix3,(v i)^2)≤∑ i : Ix3,∑ j : Ix3,c y i j*v j*v i at h
  unfold writtenEllipticNorm writtenEllipticEnergy
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change c y i j*v j*v i=c y i j*v i*v j
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_written_principal_same_density_smooth
#print axioms EMClassification.Tod4.actualFilling_native_written_principal_positive_uniform_on_actual_buffer