import integration_tod3.RestActualGenuineStationaryHarmonicShear
import integration_tod3.RestActualHarmonicDensityUnderInverseChart

/-! The representation consumed by the C30R harmonic asymptotic
proof is produced from the original same fields and their four
actually solved harmonic functions. No electrovac or gauge is
freely supplied on the output harmonic side. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 ChartCovariance StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

structure RestActualOriginalStationaryFields (Ω : Set SpaceTimeModel) where
  isOpen : IsOpen Ω
  g : Cov2
  F : Cov2
  a : SpaceTimeModel→ℝ
  b : SpaceTimeModel→ℝ
  σ : ℝ
  sign : σ=1 ∨ σ= -1
  gSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω
  FSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) Ω
  aSmooth : ContDiffOn ℝ ∞ a Ω
  bSmooth : ContDiffOn ℝ ∞ b Ω
  sym : ∀ y,(g y).transpose=g y
  alt : ∀ y∈Ω,(F y).transpose= -F y
  neg : ∀ y∈Ω,(g y).det<0
  timeNeg : ∀ y∈Ω,g y 0 0<0
  frame : ∀ y∈Ω,∃ J : FourMatrix,IsUnit J.det∧g y=J.transpose*ηLorentzFour*J
  stationary : ∀ y∈Ω,∀ i j,restWrittenMetricFirst g y 0 i j=0
  aRead : ∀ y∈Ω,∀ i,chartPartial a y i=F y 0 i
  bRead : ∀ y∈Ω,∀ i,chartPartial b y i=restWrittenSignedDual σ g F y 0 i
  physical : ∀ y∈Ω,EinsteinMaxwellAt g F y

structure RestActualSolvedHarmonicShear
    {Ω : Set SpaceTimeModel} (P : RestActualOriginalStationaryFields Ω)
    (V : Set SpaceTimeModel) where
  isOpen : IsOpen V
  coordinates : SpaceTimeModel→SpaceTimeModel
  inverseChart : SpaceTimeModel→SpaceTimeModel
  coordinatesSmooth : ContDiffOn ℝ ∞ coordinates Ω
  inverseSmooth : ContDiffOn ℝ ∞ inverseChart V
  inverse_maps : MapsTo inverseChart V Ω
  rightInverse : ∀ x∈V,coordinates (inverseChart x)=x
  positive : ∀ x∈V,0<(actualChartJacobian inverseChart x).det
  time : restActualKeepsStationaryTime inverseChart V
  solved : ∀ y∈Ω,∀ i,normOriginalActualWrittenWave P.g (fun z=>coordinates z i) y=0

def RestActualSolvedHarmonicShear.toPhysicalChart
    {Ω V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields Ω}
    (S : RestActualSolvedHarmonicShear P V) : RestActualStationaryChart V := by
  let f := S.inverseChart
  let G := actualCoordinatePull f P.g
  let B := actualCoordinatePull f P.F
  let σ := P.σ
  have J0 (x : SpaceTimeModel) (hx : x∈V) : IsUnit (actualChartJacobian f x).det :=
    isUnit_iff_ne_zero.mpr (S.positive x hx).ne'
  refine {
    isOpen := S.isOpen
    metric := G
    faraday := B
    electric := P.a ∘ f
    magnetic := P.b ∘ f
    orientation := σ
    sign := P.sign
    metricSmooth := rest_actual_coordinate_pull_written_smooth P.g f V Ω S.isOpen S.inverseSmooth S.inverse_maps P.gSmooth
    fieldSmooth := rest_actual_coordinate_pull_written_smooth P.F f V Ω S.isOpen S.inverseSmooth S.inverse_maps P.FSmooth
    electricSmooth := P.aSmooth.comp S.inverseSmooth S.inverse_maps
    magneticSmooth := P.bSmooth.comp S.inverseSmooth S.inverse_maps
    symmetric := actual_coordinatePull_symmetric P.g f P.sym
    negativeDet := fun x hx=>actual_coordinatePull_negative_det P.g f x (P.neg _ (S.inverse_maps hx)) (J0 x hx)
    timelike := ?_
    LorentzFrame := ?_
    stationaryMetric := rest_actual_written_stationarity_transfers_to_true_harmonic_shear P.g f V Ω S.isOpen P.isOpen
      S.inverseSmooth S.inverse_maps P.gSmooth S.time P.stationary
    skew := ?_
    electricRead := ?_
    magneticRead := ?_
    harmonicDensity := rest_actual_harmonic_density_from_the_four_true_solved_coordinates P.g f S.coordinates
      V Ω S.isOpen P.isOpen S.inverseSmooth S.inverse_maps P.gSmooth S.coordinatesSmooth S.rightInverse
        P.sym P.neg J0 S.solved
    physical := actual_EinsteinMaxwell_pull_written_chart P.g P.F f V Ω S.isOpen P.isOpen
      S.inverseSmooth S.inverse_maps S.positive P.gSmooth P.FSmooth P.sym P.alt P.neg P.physical }
  · intro x hx
    have E := rest_actual_time_preserving_twoform_exact_contraction P.g f x (S.time x hx) 0
    change G x 0 0<0
    change G x 0 0=_ at E
    rw [E,Finset.sum_eq_single 0]
    · rw [S.time x hx,ite_eq_left rfl,one_mul]
      exact P.timeNeg (f x) (S.inverse_maps hx)
    · intro j _ hj
      rw [S.time x hx,ite_eq_right hj,zero_mul]
    · simp
  · intro x hx
    obtain ⟨J,Jg,hG⟩ := P.frame (f x) (S.inverse_maps hx)
    let K := actualChartJacobian f x
    refine ⟨J*K,by simpa only [Matrix.det_mul] using Jg.mul (J0 x hx),?_⟩
    change K.transpose*P.g (f x)*K=(J*K).transpose*ηLorentzFour*(J*K)
    rw [hG,Matrix.transpose_mul]
    noncomm_ring
  · intro x hx a b
    have E : (B x).transpose= -B x := by
      unfold B actualCoordinatePull
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,P.alt (f x) (S.inverse_maps hx),
        Matrix.neg_mul,Matrix.mul_neg,mul_assoc]
    exact congrArg (fun M : Mat=>M b a) E
  · intro x hx i
    have df := ((S.inverseSmooth x hx).contDiffAt (S.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have du := ((P.aSmooth _ (S.inverse_maps hx)).contDiffAt
      (P.isOpen.mem_nhds (S.inverse_maps hx))).differentiableAt (by simp)
    exact rest_actual_potential_pull_preserves_same_time_contraction P.F P.a f x df du
      (S.time x hx) (P.aRead _ (S.inverse_maps hx)) i
  · intro x hx i
    have df := ((S.inverseSmooth x hx).contDiffAt (S.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have du := ((P.bSmooth _ (S.inverse_maps hx)).contDiffAt
      (P.isOpen.mem_nhds (S.inverse_maps hx))).differentiableAt (by simp)
    have E := rest_actual_potential_pull_preserves_same_time_contraction (restWrittenSignedDual σ P.g P.F)
      P.b f x df du (S.time x hx) (P.bRead _ (S.inverse_maps hx)) i
    rw [←rest_actual_signed_Hodge_transfers_same_orientation P.g P.F f x σ
      (P.neg _ (S.inverse_maps hx)) (S.positive x hx)] at E
    exact E

theorem RestActualSolvedHarmonicShear.physical_chart_is_literal
    {Ω V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields Ω}
    (S : RestActualSolvedHarmonicShear P V) :
    S.toPhysicalChart.metric=actualCoordinatePull S.inverseChart P.g ∧
    S.toPhysicalChart.faraday=actualCoordinatePull S.inverseChart P.F ∧
    S.toPhysicalChart.electric=P.a ∘ S.inverseChart ∧
    S.toPhysicalChart.magnetic=P.b ∘ S.inverseChart ∧
    S.toPhysicalChart.orientation=P.σ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms RestActualSolvedHarmonicShear.toPhysicalChart
#print axioms RestActualSolvedHarmonicShear.physical_chart_is_literal
end
end EMClassification.Tod3.RestHarmonic
