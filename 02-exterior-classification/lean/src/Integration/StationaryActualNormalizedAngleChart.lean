import integration_tod3.StationaryActualRankAngleFamily
import integration_tod3.StationaryActualAngularMaxwellSource
import integration_tod3.StationaryActualZetaChart

/-! Read σ and ζ as functions on the same stationary open
chart. They come from angular derivatives of the actual scalar D
and primitive w; their time normalization is not an added
condition on the Ricci variation geometry. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set
open scoped Topology BigOperators ContDiff
open StationaryRicci
noncomputable section

def angleScalarDot (D : ℝ→SpaceTimeModel→ℝ) (θ : ℝ) (x : SpaceTimeModel) : ℝ :=
  angleTimeSlot (fun z=>D z.1 z.2) θ x

def actualAngleSigma (D : ℝ→SpaceTimeModel→ℝ) (θ : ℝ) (x : SpaceTimeModel) : ℝ :=
  angleScalarDot D θ x/D θ x

def actualAngleZetaField (D : ℝ→SpaceTimeModel→ℝ) (w : ℝ→SpaceTimeModel→V4)
    (θ : ℝ) (x : SpaceTimeModel) : V4 :=
  actualZeta (D θ x) (angleScalarDot D θ x) (w θ x) (angleOneFormDot w θ x)

theorem actual_angle_stationarity_passes_to_derivative
    (F : ℝ→SpaceTimeModel→ℝ) (θ : ℝ) (U : Set SpaceTimeModel)
    (hs : ∀ᶠ t in 𝓝 θ,translationInvariantOn (eAxis 0) (F t) U) :
    translationInvariantOn (eAxis 0) (angleScalarDot F θ) U := by
  intro a x hx hx'
  have E : (fun t=>F t (x+a • eAxis 0))=ᶠ[𝓝 θ] (fun t=>F t x) :=
    hs.mono (fun _ h=>h a x hx hx')
  exact E.deriv_eq

theorem actual_sigma_zeta_stationary_chart
    (D : ℝ→SpaceTimeModel→ℝ) (w : ℝ→SpaceTimeModel→V4) (θ : ℝ) (U : Set SpaceTimeModel)
    (hD : ∀ᶠ t in 𝓝 θ,translationInvariantOn (eAxis 0) (D t) U)
    (hW : ∀ i,∀ᶠ t in 𝓝 θ,translationInvariantOn (eAxis 0) (fun x=>w t x i) U) :
    translationInvariantOn (eAxis 0) (actualAngleSigma D θ) U ∧
      ∀ i,translationInvariantOn (eAxis 0) (fun x=>actualAngleZetaField D w θ x i) U := by
  have hd := actual_angle_stationarity_passes_to_derivative D θ U hD
  have hw (i : Ix4) := actual_angle_stationarity_passes_to_derivative (fun t x=>w t x i) θ U (hW i)
  constructor
  · intro a x hx hx'
    unfold actualAngleSigma
    rw [hd a x hx hx',hD.self_of_nhds a x hx hx']
  · intro i a x hx hx'
    have hu : angleOneFormDot w θ (x+a • eAxis 0) i=angleOneFormDot w θ x i := hw i a x hx hx'
    have fwd : w θ (x+a • eAxis 0) i=w θ x i := (hW i).self_of_nhds a x hx hx'
    unfold actualAngleZetaField actualZeta
    dsimp only
    rw [hu,fwd,hd a x hx hx',hD.self_of_nhds a x hx hx']

theorem actual_sigma_zeta_normalized_chart
    (D : ℝ→SpaceTimeModel→ℝ) (w : ℝ→SpaceTimeModel→V4) (θ : ℝ) (x : SpaceTimeModel)
    (hD0 : D θ x≠0)
    (hD : DifferentiableAt ℝ (fun t=>D t x) θ)
    (hW : ∀ i,DifferentiableAt ℝ (fun t=>w t x i) θ)
    (hNormal : ∀ᶠ t in 𝓝 θ,w t x 0=1-D t x) :
    actualAngleZetaField D w θ x 0= -actualAngleSigma D θ x := by
  have normT : ∀ᶠ t in 𝓝 θ,(∑ i,stationTime i*w t x i)=1-D t x := by
    filter_upwards [hNormal] with t ht
    simpa [stationTime,ite_mul] using ht
  have ht := actual_rank_normalization_deriv stationTime (fun t=>w t x) (fun t=>D t x)
    θ (angleScalarDot D θ x) (angleOneFormDot w θ x) hD.hasDerivAt
    (fun i=>(hW i).hasDerivAt) normT
  have h := actual_rank_generator_time stationTime (w θ x) (angleOneFormDot w θ x)
    (D θ x) (angleScalarDot D θ x) hD0 normT.self_of_nhds ht
  have hh : actualAngleSigma D θ x+actualAngleZetaField D w θ x 0=0 := by
    simpa [stationTime,ite_mul,actualAngleSigma,actualAngleZetaField] using h
  linarith only [hh]

theorem actual_rankMetric_writtenAnglePerturbation
    (g₀ : Cov2) (D : ℝ→SpaceTimeModel→ℝ) (w : ℝ→SpaceTimeModel→V4)
    (θ : ℝ) (x : SpaceTimeModel)
    (hD0 : D θ x≠0)
    (hD : DifferentiableAt ℝ (fun t=>D t x) θ)
    (hW : ∀ i,DifferentiableAt ℝ (fun t=>w t x i) θ)
    (hNormal : w θ x 0=1-D θ x)
    (hg : (g₀ x).transpose=g₀ x) (i j : Ix4) :
    let g : ℝ→Cov2 := fun t=>transformedPhysicalMetric (fun _=>stationTime) (w t) (D t) g₀
    metricAnglePerturbation g θ x i j=
      writtenRankMetric (g θ) (actualAngleSigma D θ) (writtenStationaryY (g θ))
        (actualAngleZetaField D w θ) x i j := by
  let g : ℝ→Cov2 := fun t=>transformedPhysicalMetric (fun _=>stationTime) (w t) (D t) g₀
  let V := actualAngleZetaField D w θ x
  let σ := actualAngleSigma D θ x
  let M := rankTerm stationTime V
  have hN : (∑ i,stationTime i*w θ x i)=1-D θ x := by
    simpa [stationTime,ite_mul] using hNormal
  have hDg := actual_rank_metric_angleDerivative (g₀ x) stationTime (fun t=>w t x) (fun t=>D t x)
    θ (angleScalarDot D θ x) (angleOneFormDot w θ x) hD0 hD.hasDerivAt
    (fun k=>(hW k).hasDerivAt) hN i j
  have h0 : (g θ x).transpose=g θ x := by
    change (actualRankMetric (g₀ x) stationTime (w θ x) (D θ x)).transpose=
      actualRankMetric (g₀ x) stationTime (w θ x) (D θ x)
    unfold actualRankMetric
    simp only [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,hg,mul_assoc]
  have hSym (a b : Ix4) : g θ x a b=g θ x b a :=
    congrArg (fun M : R4=>M b a) h0
  change HasDerivAt (fun t=>g t x i j)
      ((M.transpose*g θ x+g θ x*M+σ • g θ x) i j) θ at hDg
  change deriv (fun t=>g t x i j) θ=
    σ*g θ x i j+(g θ x 0 i)*V j+V i*(g θ x 0 j)
  rw [hDg.deriv,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [actual_rank_covariant_metric_jet (g θ x) V hSym i j]
  ring

#print axioms actual_angle_stationarity_passes_to_derivative
#print axioms actual_sigma_zeta_stationary_chart
#print axioms actual_sigma_zeta_normalized_chart
#print axioms actual_rankMetric_writtenAnglePerturbation
end
end EMClassification.Tod3.StationaryTransform

