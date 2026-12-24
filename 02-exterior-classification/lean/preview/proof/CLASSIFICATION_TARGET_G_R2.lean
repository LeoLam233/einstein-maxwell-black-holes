import MODEL_FOUNDATION_R3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- Original definition block: MODEL_PHYSICAL_READOUT. -/
namespace EMClassification.KNParameters
noncomputable section
open Filter
open scoped Topology

def sigmaPolar (p : KNParameters) (r θ : ℝ) : ℝ :=
  r^2+p.spin^2 * (Real.cos θ)^2

def angularDenom (p : KNParameters) (r θ : ℝ) : ℝ :=
  (r^2 + p.spin^2)^2-p.spin^2*p.delta r*(Real.sin θ)^2

theorem angularDenom_form (p : KNParameters) (r θ : ℝ) :
    p.angularDenom r θ =
      (r^2+p.spin^2)*p.sigmaPolar r θ +
      p.spin^2*(2*p.mass*r-p.qsq)*(Real.sin θ)^2 := by
  unfold angularDenom sigmaPolar delta
  nlinarith only [congrArg (fun t : ℝ => p.spin^2*(r^2+p.spin^2)*t) (Real.sin_sq_add_cos_sq θ)]

theorem angularDenom_pos (p : KNParameters) {r : ℝ} (hr : p.outerRadius < r) (θ : ℝ) :
    0 < p.angularDenom r θ := by
  have hm : p.mass ≤ p.outerRadius := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have rp : 0 < r := p.mass_pos.trans (hm.trans_lt hr)
  have hl := mul_lt_mul_of_pos_left (hm.trans_lt hr) p.mass_pos
  have hq : 0 < 2*p.mass*r-p.qsq := by
    unfold qsq
    nlinarith only [hl, p.discriminant_nonneg, sq_pos_of_pos p.mass_pos, sq_nonneg p.spin]
  rw [angularDenom_form]
  unfold sigmaPolar
  positivity
def axialShift (p : KNParameters) (r θ : ℝ) : ℝ :=
  -p.spin*(2*p.mass*r-p.qsq)/p.angularDenom r θ

def stationaryLapse (p : KNParameters) (r θ : ℝ) : ℝ :=
  Real.sqrt (p.sigmaPolar r θ*p.delta r/p.angularDenom r θ)

def angularPhiPhi (p : KNParameters) (r θ : ℝ) : ℝ :=
  p.angularDenom r θ / p.sigmaPolar r θ * (Real.sin θ)^2

/-- Actual KN slice component on the open BL angular chart. The
    geometric equality to the second fundamental form is a proof
    obligation using the same metric and future normal. -/
def KRadialAxial (p : KNParameters) (r θ : ℝ) : ℝ :=
  - p.angularPhiPhi r θ * deriv (fun ρ => p.axialShift ρ θ) r /
    (2 * p.stationaryLapse r θ)

def orientedAreaDensity (p : KNParameters) (r θ : ℝ) : ℝ :=
  Real.sqrt (p.sigmaPolar r θ * p.angularPhiPhi r θ)

def radialUnit (p : KNParameters) (r θ : ℝ) : ℝ :=
  Real.sqrt (p.delta r / p.sigmaPolar r θ)

/-- Actual axial integral on the model time slice, with the azimuthal
    integral 2π performed. The sign follows the public realization. -/
def modelAngularMomentumCut (p : KNParameters) (r : ℝ) : ℝ :=
  -(2 * Real.pi)/(8 * Real.pi) *
    (∫ θ in (0:ℝ)..Real.pi, p.KRadialAxial r θ *
      p.radialUnit r θ * p.orientedAreaDensity r θ)

def CalibratesAngularMomentum (p : KNParameters) : Prop :=
  Tendsto p.modelAngularMomentumCut atTop (𝓝 (p.mass*p.spin))

def horizonAngularVelocity (p : KNParameters) : ℝ :=
  p.spin/(p.outerRadius^2+p.spin^2)

end
end EMClassification.KNParameters

/- Actual model geometric end readouts. -/
namespace EMClassification
open scoped BigOperators
noncomputable section

namespace KNParameters

def rootAngularVelocity (p : KNParameters) : ℝ :=
  p.spin/(p.outerRadius^2+p.spin^2)

/-- The squared norm of the actual fixed horizon generator K, read in
    the regular full ingoing model, including its two polar limits.
    This is the zero-radial-velocity restriction of that metric. -/
def ingoingGeneratorNorm (p : KNParameters) (r z : ℝ) : ℝ :=
  let ω := p.rootAngularVelocity
  let A := r^2+p.spin^2
  let σ := r^2+p.spin^2*z^2
  (-(p.delta r)*(1-p.spin*ω*(1-z^2))^2 + (1-z^2)*(A*ω-p.spin)^2) / σ

/-- Same ingoing collar mixed metric slot g(K,∂r). -/
def ingoingGeneratorRadial (p : KNParameters) (z : ℝ) : ℝ :=
  1-p.spin*p.rootAngularVelocity*(1-z^2)

/-- The source conclusion expresses actual surface gravity as the
    fixed generator-norm derivative at the model horizon. It does not
    identify all ambient future horizon components with intrinsic ends. -/
def GeometricEndDegeneracy (p : KNParameters) : Prop :=
  ∃ κ : ℝ,
    (∀ z : ℝ, z^2 ≤ 1 →
      p.ingoingGeneratorNorm p.outerRadius z = 0 ∧
      0 < p.ingoingGeneratorRadial z ∧
      deriv (fun r => p.ingoingGeneratorNorm r z) p.outerRadius =
        -2*κ*p.ingoingGeneratorRadial z) ∧
    (κ = 0 ↔ p.mass^2 = p.spin^2+p.electric^2+p.magnetic^2)

end KNParameters

namespace MPCenters
variable {k : ℕ}

/-- The surviving regular part at the actual i-th centre, with every
    other true centre retained in the same MP harmonic function. -/
def collarRegularPart (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) : ℝ :=
  1 + ∑ j : Fin k, if j=i then 0 else
    let y : Spatial := fun a => P.center i a+r*n a-P.center j a
    P.mass j / Real.sqrt (spatialDot y y)

def collarScaledH (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) : ℝ :=
  P.mass i+r*P.collarRegularPart i r n

def ingoingGeneratorNorm (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) : ℝ :=
  -(r/P.collarScaledH i r n)^2

def ingoingGeneratorRadial (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) : ℝ :=
  ((P.mass i+r*P.collarRegularPart i 0 n)/P.collarScaledH i r n)^2

/-- Every centre, in the same common electric gauge and normalized
    generator, has vanishing model surface gravity. -/
def GeometricEndDegeneracy (P : MPCenters k) : Prop :=
  ∀ (i : Fin k) (n : Spatial), spatialDot n n = 1 →
    P.ingoingGeneratorNorm i 0 n = 0 ∧
    0 < P.ingoingGeneratorRadial i 0 n ∧
    deriv (fun r => P.ingoingGeneratorNorm i r n) 0 = 0

end MPCenters
end
end EMClassification

/- Original definition block: CLASSIFICATION_ROOT. -/
namespace EMClassification
open Set Function Filter Topology
open scoped Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
variable [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def angularDirection (θ φ : ℝ) : SpaceModel :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Oriented integral of an actual bilinear alternating tensor on the
    chosen coordinate sphere. Polar endpoint coordinates have measure zero. -/
def coordinateSphereFlux (B : MetricField M) (ι : SpaceModel → M) (r : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..2*Real.pi,
    let cθ := fun a => ι (r • angularDirection a φ)
    let cφ := fun a => ι (r • angularDirection θ a)
    B (cθ θ) (velocity cθ θ) (velocity cφ φ))

/-- The unrotated centre charges are read through the same physical
    diffeomorphism as the two-form, not from independent model data. -/
def MPCenterSphereChart {k : ℕ} (P : MPCenters k) (i : Fin k)
    (v : SpaceModel) : SpaceTimeModel :=
  WithLp.toLp 2 (Fin.cases 0 (fun j => P.center i j + v j))

def MPPhysicalCenterCharges (H : ClassificationInput (M:=M) (S:=S))
    {k : ℕ} (P : MPCenters k) (θ : ℝ)
    (h : ChartDiffeo H.outside (MPregion P)) (D : MetricField M) : Prop :=
  ∀ i : Fin k, ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    (∀ v : SpaceModel, ‖v‖ = ρ → MPCenterSphereChart P i v ∈ MPregion P) ∧
    coordinateSphereFlux D (h.invFun ∘ MPCenterSphereChart P i) ρ =
      P.mass i * Real.cos θ ∧
    coordinateSphereFlux H.F (h.invFun ∘ MPCenterSphereChart P i) ρ =
      P.mass i * Real.sin θ

def ChargesFrom (H : ClassificationInput (M:=M) (S:=S)) (D : MetricField M)
    (qe qm : ℝ) : Prop :=
  ActualDualOn H.outside H.g H.F D ∧
  ∃ R ≥ H.R, ∀ r > R,
    coordinateSphereFlux D H.selectedEnd.ι r = qe ∧ coordinateSphereFlux H.F H.selectedEnd.ι r = qm

def OriginalCharges (H : ClassificationInput (M:=M) (S:=S)) (qe qm : ℝ) : Prop :=
  ∃ D : MetricField M, ChargesFrom H D qe qm

def spatialOf (x : SpaceTimeModel) : SpaceModel :=
  WithLp.toLp 2 (fun i : Ix3 => x i.succ)

def restTail (R : ℝ) : Set SpaceTimeModel := {x | R < ‖spatialOf x‖}
def eta (i j : Ix4) : ℝ := if i = j then if i = 0 then -1 else 1 else 0
def decayMonopole (m : ℝ) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  eta i j + (if i=j then 2*m / ‖spatialOf x‖ else 0)

/-- Actual stationary rest-chart read of the mass coefficient, with a
    remainder smaller than 1/r. Stronger conormal symbol bounds are
    part of the original proof of this read, rather than its definition. -/
def ReadsRestMassAt (H : ClassificationInput (M:=M) (S:=S)) (m scale : ℝ) : Prop :=
  NormalizesAtEnd H scale ∧
  ∃ R > 0, ∃ O : Set M, IsOpen O ∧ O ⊆ H.outside ∧
  ∃ R₁ ≥ H.R, MapsTo H.selectedEnd.ι {X | R₁ < ‖X‖} O ∧
  ∃ h : ChartDiffeo (restTail R) O,
    (∀ x ∈ restTail R, mfderiv STModel STModel h.toFun x (eAxis 0) =
      scale • H.T (h.toFun x)) ∧
    ∀ ε > (0 : ℝ), ∃ R₂ ≥ R, ∀ x ∈ restTail R₂, ∀ i j : Ix4,
      let J := mfderiv STModel STModel h.toFun x
      ‖spatialOf x‖ * |H.g (h.toFun x) (J (eAxis i)) (J (eAxis j)) -
        decayMonopole m x i j| < ε

def ReadsRestMass (H : ClassificationInput (M:=M) (S:=S)) (m : ℝ) : Prop :=
  ∃ scale, ReadsRestMassAt H m scale

/-- The charge-pair and mass readback refer to the same original stationary
    spacetime. The angular-momentum value for KN is calibrated by the
    explicit normalized stationary model slices. -/
def ExteriorClassificationConclusion (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∃ out : TopologicalEnd (OrbitSpace H.flow H.outside),
    IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out ∧
    ∃ k : ℕ, 0 < k ∧ Nonempty (Fin k ≃ InnerEnds H.flow H.outside out) ∧
    ∃ (qe qm m scale : ℝ) (D : MetricField M), ChargesFrom H D qe qm ∧ ReadsRestMassAt H m scale ∧
      ((k = 1 ∧ ∃ (p : KNParameters) (θ : ℝ),
        MatchesElectricKNAt H p scale θ ∧ p.CalibratesAngularMomentum ∧ p.GeometricEndDegeneracy ∧
        p.mass = m ∧ qe = p.electric * Real.cos θ ∧ qm = p.electric * Real.sin θ) ∨
       (2 ≤ k ∧ ∃ (P : MPCenters k) (θ : ℝ) (h : ChartDiffeo H.outside (MPregion P)),
         MatchesMPInAt H P scale θ h ∧ P.GeometricEndDegeneracy ∧ MPPhysicalCenterCharges H P θ h D ∧
         m = ∑ i, P.mass i ∧ qe = m * Real.cos θ ∧ qm = m * Real.sin θ))

/-- This declaration is the forward theorem statement, not a proof. -/
def ExteriorClassificationStatement : Prop :=
  ∀ H : ClassificationInput (M:=M) (S:=S), ExteriorClassificationConclusion H

end
end EMClassification

/- Original definition block: CLASSIFICATION_REALIZATION. -/
namespace EMClassification
open Set Function
open scoped BigOperators Manifold ContDiff
noncomputable section

/-- An ambient realization packages genuine instance types and the
    hypotheses actually required by the public root. The open model
    itself is not supplied as a fictitious ambient horizon. -/
structure AmbientRealization where
  Ambient : Type
  Cut : Type
  ambientTopology : TopologicalSpace Ambient
  cutTopology : TopologicalSpace Cut
  ambientCharts :
    letI := ambientTopology
    ChartedSpace SpaceTimeModel Ambient
  cutCharts :
    letI := cutTopology
    ChartedSpace SpaceModel Cut
  ambientManifold :
    letI := ambientTopology
    letI := ambientCharts
    IsManifold STModel ∞ Ambient
  cutManifold :
    letI := cutTopology
    letI := cutCharts
    IsManifold CutModel ∞ Cut
  data :
    letI := ambientTopology
    letI := cutTopology
    letI := ambientCharts
    letI := cutCharts
    letI := ambientManifold
    letI := cutManifold
    ClassificationInput (M:=Ambient) (S:=Cut)

/-- Realizations have the requested number of actual orbit-space ends. -/
def AmbientRealization.hasInnerEndCount (A : AmbientRealization) (k : ℕ) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  let H := A.data
  ∃ out : TopologicalEnd (OrbitSpace H.flow H.outside),
    IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out ∧
    Nonempty (Fin k ≃ InnerEnds H.flow H.outside out)

def AmbientRealization.readsMP (A : AmbientRealization) {k : ℕ} (P : MPCenters k) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  let H := A.data
  ∃ (scale : ℝ) (h : ChartDiffeo H.outside (MPregion P)) (D : MetricField A.Ambient),
    MatchesMPInAt H P scale 0 h ∧ P.GeometricEndDegeneracy ∧ ReadsRestMassAt H (∑ i, P.mass i) scale ∧
    ChargesFrom H D (∑ i, P.mass i) 0 ∧ MPPhysicalCenterCharges H P 0 h D

/-- Keep the original dyonic charge pair. The matching representative
    in the electric normal form carries its Euclidean charge magnitude. -/
def AmbientRealization.readsKN (A : AmbientRealization) (p : KNParameters) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  let H := A.data
  ∃ pe : KNParameters, pe.mass = p.mass ∧ pe.spin = p.spin ∧ pe.magnetic = 0 ∧
    pe.electric = Real.sqrt p.qsq ∧
    ∃ scale θ : ℝ, MatchesElectricKNAt H pe scale θ ∧ pe.GeometricEndDegeneracy ∧ ReadsRestMassAt H p.mass scale ∧
      OriginalCharges H p.electric p.magnetic ∧
      p.electric = pe.electric * Real.cos θ ∧ p.magnetic = pe.electric * Real.sin θ

/-- Original reverse direction: all admissible KN parameters, including
    equality, and every positive distinct MP configuration occur. -/
def RealizationStatement : Prop :=
  (∀ p : KNParameters, ∃ A : AmbientRealization, A.hasInnerEndCount 1 ∧ A.readsKN p) ∧
  ∀ k : ℕ, 2 ≤ k → ∀ P : MPCenters k, ∃ A : AmbientRealization,
    A.hasInnerEndCount k ∧ A.readsMP P

end
end EMClassification

/- Original definition block: ROOT_SIGNATURES. -/
namespace EMClassification
open scoped Manifold ContDiff
universe u v

/-- The two literal directions of the published classification. This
    is the target proposition, with no theorem body or auxiliary axiom. -/
def PublishedClassificationTarget : Prop :=
  (∀ (M : Type u) (S : Type v) [TopologicalSpace M] [TopologicalSpace S]
      [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
      [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S],
      ExteriorClassificationStatement (M:=M) (S:=S)) ∧
  RealizationStatement

end EMClassification

#print axioms EMClassification.KNParameters.GeometricEndDegeneracy
#print axioms EMClassification.MPCenters.GeometricEndDegeneracy
#print axioms EMClassification.MPPhysicalCenterCharges
#print axioms EMClassification.ExteriorClassificationStatement
#print axioms EMClassification.RealizationStatement
#print axioms EMClassification.PublishedClassificationTarget
