import INPUT_FOUNDATION
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/- Original definition block: MODELS. -/
/-! Concrete formula layer for §Realization of the pinned public long draft.
    This is not the classification statement or a field equation proof. -/
namespace EMClassification
open scoped BigOperators
noncomputable section

abbrev Spatial := Fin 3 → ℝ

def spatialDot (x y : Spatial) : ℝ := ∑ i, x i * y i

structure KNParameters where
  mass : ℝ
  spin : ℝ
  electric : ℝ
  magnetic : ℝ
  mass_pos : 0 < mass
  spin_nonneg : 0 ≤ spin
  discriminant_nonneg : 0 ≤ mass^2 - spin^2 - electric^2 - magnetic^2

namespace KNParameters
def qsq (p : KNParameters) := p.electric^2 + p.magnetic^2
def outerRadius (p : KNParameters) := p.mass + Real.sqrt (p.mass^2-p.spin^2-p.qsq)
def delta (p : KNParameters) (r : ℝ) := r^2+p.spin^2-2*p.mass*r+p.qsq
def sigma (p : KNParameters) (r : ℝ) (n : Spatial) := r^2+p.spin^2*(n 2)^2
def degenerate (p : KNParameters) : Prop := p.mass^2 = p.spin^2 + p.qsq
def angularMomentum (p : KNParameters) := p.mass * p.spin

/-- Points of the exterior are real stationary time, radius > r+, and a unit direction. -/
abbrev Point (p : KNParameters) :=
  ℝ × {r : ℝ // p.outerRadius < r} × {n : Spatial // spatialDot n n = 1}

/-- The angular component below represents an embedded tangent vector to the unit sphere. -/
abbrev Slot := ℝ × ℝ × Spatial

def axisForm (n v : Spatial) : ℝ := n 0 * v 1 - n 1 * v 0

/-- Boyer–Lindquist bilinear form, written using an axis-smooth angular one-form. -/
def metric (p : KNParameters) (x : p.Point) (v w : Slot) : ℝ :=
  let r := x.2.1.val
  let n := x.2.2.val
  let A := r^2+p.spin^2
  let sigmaVal := p.sigma r n
  let Δ := p.delta r
  let angularV := axisForm n v.2.2
  let angularW := axisForm n w.2.2
  (((p.spin^2)*(1-(n 2)^2)-Δ)/sigmaVal)*v.1*w.1 +
    (sigmaVal/Δ)*v.2.1*w.2.1 + sigmaVal*spatialDot v.2.2 w.2.2 -
    (p.spin*(2*p.mass*r-p.qsq)/sigmaVal)*(v.1*angularW+w.1*angularV) +
    (p.spin^2*(A+sigmaVal-Δ)/sigmaVal)*angularV*angularW

/-- Unit-charge stationary potential; physical dyonic form is the linear
    combination of its exterior derivative and its Hodge dual, with the
    oriented charge signs checked against the actual sphere periods. -/
def unitPotential (p : KNParameters) (x : p.Point) (v : Slot) : ℝ := by
  let r : ℝ := x.2.1.val
  let n : Spatial := x.2.2.val
  let axial : ℝ := axisForm n v.2.2
  exact -(r / p.sigma r n) * (v.1 - p.spin * axial)

/- The actual tangent slots of the product with the embedded sphere. -/
abbrev TangentSlot (p : KNParameters) (x : p.Point) :=
  {w : Slot // spatialDot x.2.2.val w.2.2 = 0}

def metricOnTangent (p : KNParameters) (x : p.Point)
    (v w : p.TangentSlot x) : ℝ := p.metric x v.val w.val

/-- The unit electric two-form d[-(r/Sigma)(dt-a lambda)], written
    directly on tangent slots. The Hodge-rotated magnetic term is
    taken only after orienting the Lorentz tangent frame. -/
def unitElectricRaw (p : KNParameters) (x : p.Point) (v w : Slot) : ℝ :=
  let r := x.2.1.val
  let n := x.2.2.val
  let sigmaVal := p.sigma r n
  let C := r/sigmaVal
  let dC := fun z : Slot =>
    (sigmaVal*z.2.1-r*(2*r*z.2.1+2*p.spin^2*n 2*z.2.2 2))/sigmaVal^2
  let a := p.spin
  let l := axisForm n
  (dC w)*(v.1-a*l v.2.2) -
    (dC v)*(w.1-a*l w.2.2) +
    2*a*C*(v.2.2 0*w.2.2 1-v.2.2 1*w.2.2 0)
def unitElectric (p : KNParameters) (x : p.Point) (v w : p.TangentSlot x) : ℝ :=
  p.unitElectricRaw x v.val w.val

end KNParameters

structure MPCenters (k : ℕ) where
  center : Fin k → Spatial
  mass : Fin k → ℝ
  mass_pos : ∀ i, 0 < mass i
  distinct : Function.Injective center

namespace MPCenters
variable {k : ℕ}

abbrev Exterior (p : MPCenters k) := {x : Spatial // ∀ i, x ≠ p.center i}

def H (p : MPCenters k) (x : p.Exterior) : ℝ :=
  1 + ∑ i, p.mass i / Real.sqrt (spatialDot (x.val-p.center i) (x.val-p.center i))

def metric (p : MPCenters k) (x : ℝ × p.Exterior) (v w : ℝ × Spatial) : ℝ :=
  -(p.H x.2)^(-2 : ℤ)*v.1*w.1 + (p.H x.2)^2 * spatialDot v.2 w.2

def dH (p : MPCenters k) (x : p.Exterior) (v : Spatial) : ℝ :=
  - ∑ i, p.mass i * spatialDot (x.val-p.center i) v /
    (Real.sqrt (spatialDot (x.val-p.center i) (x.val-p.center i)))^3

/-- Actual coordinate formula for d(H^{-1}) ∧ dτ. -/
def maxwell (p : MPCenters k) (x : p.Exterior) (v w : ℝ × Spatial) : ℝ :=
  -(p.H x)^(-2 : ℤ)*(p.dH x v.2*w.1-p.dH x w.2*v.1)
end MPCenters
end
end EMClassification

/- Original definition block: MODEL_COMPARISON. -/
namespace EMClassification
open Set Function
open scoped Manifold ContDiff
noncomputable section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
variable [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceTimeModel N]

/-- An actual diffeomorphism of specified open spacetime regions,
    not an equivalence of coordinate names or a generic Isometric Prop. -/
structure ChartDiffeo (D : Set M) (E : Set N) where
  toFun : M → N
  invFun : N → M
  mapsTo : MapsTo toFun D E
  mapsInv : MapsTo invFun E D
  left_inv : LeftInvOn invFun toFun D
  right_inv : RightInvOn invFun toFun E
  smooth : ContMDiffOn STModel STModel ∞ toFun D
  inv_smooth : ContMDiffOn STModel STModel ∞ invFun E

/-- Transition determinant in the actual ambient smooth chart labels.
    No compatibility via F is substituted for Jacobian orientation. -/
def orientationTransitionDet (p q y : N) : ℝ :=
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let J := fderiv ℝ (f ∘ e.symm) (e y)
  (Matrix.of (fun i j : Ix4 => (J (eAxis j)) i)).det

/-- A genuine orientation on the exterior, spelled as local signs
    with the actual derivative-transition cocycle. It is an output
    witness, not a global ambient orientability prerequisite. -/
structure ActualOrientationOn (D : Set N) where
  sign : N → SpaceTimeModel → ℝ
  continuous : ∀ p : N,
    ContinuousOn (sign p) ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' D)
  sign_unit : ∀ p : N, ∀ x ∈ (extChartAt STModel p).target,
    (extChartAt STModel p).symm x ∈ D → (sign p x = 1 ∨ sign p x = -1)
  transitions : ∀ p q y : N, y ∈ D → y ∈ (extChartAt STModel p).source →
    y ∈ (extChartAt STModel q).source →
    0 < sign p ((extChartAt STModel p) y) * sign q ((extChartAt STModel q) y) *
      orientationTransitionDet p q y

/-- The same physical two-form dual has simultaneous chart readbacks
    with one compatible orientation, including across zeros of F. -/
def ActualDualOn (D : Set N) (g F dual : MetricField N) : Prop :=
  ∃ ε : ActualOrientationOn D,
  ∀ p : N, ∀ x ∈ (extChartAt STModel p).target,
    (extChartAt STModel p).symm x ∈ D →
    ∀ i j, coordTensor dual p x i j =
      ε.sign p x * hodgeTwo (coordTensor g p) (coordTensor F p) x i j

/-- Simultaneous matching of the actual tensors and the stationary
    generator. One positive time normalization and one duality angle
    are fixed over the entire exterior. -/
def IsStationaryElectrovacModel (D : Set M) (E : Set N)
    (g F : MetricField M) (T : (x : M) → TVec x)
    (g₀ F₀ : MetricField N) (T₀ : (x : N) → TVec x)
    (normalizedScale θ : ℝ) : Prop :=
  0 < normalizedScale ∧
  ∃ dual₀ : MetricField N, ActualDualOn E g₀ F₀ dual₀ ∧
  ∃ h : ChartDiffeo D E, ∀ x ∈ D,
      let J := mfderiv STModel STModel h.toFun x
      J (normalizedScale • T x) = T₀ (h.toFun x) ∧
      (∀ u v, g x u v = g₀ (h.toFun x) (J u) (J v)) ∧
      ∀ u v, F x u v =
        Real.cos θ * F₀ (h.toFun x) (J u) (J v) +
        Real.sin θ * dual₀ (h.toFun x) (J u) (J v)

end
end EMClassification

/- Original definition block: MP_CLASSIFICATION_BRANCH. -/
namespace EMClassification
open Set Function
open scoped Manifold ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The defined positive reparameterization normalizes the actual input
    Killing direction at the selected end; no new constant is fitted per sector. -/
def NormalizesAtEnd (H : ClassificationInput (M:=M) (S:=S)) (scale : ℝ) : Prop :=
  0 < scale ∧
  ∀ ε > (0 : ℝ), ∃ R ≥ H.R, ∀ X : SpaceModel, R < ‖X‖ →
    let p := H.selectedEnd.ι X
    |H.g p (scale • H.T p) (scale • H.T p) + 1| < ε

def MPspace (Y : SpaceTimeModel) : Spatial := fun i => Y i.succ

def MPregion {k : ℕ} (P : MPCenters k) : Set SpaceTimeModel :=
  {Y | ∀ i, MPspace Y ≠ P.center i}

def MPchartPoint {k : ℕ} (P : MPCenters k) {Y : SpaceTimeModel}
    (h : Y ∈ MPregion P) : ℝ × P.Exterior := (Y 0, ⟨MPspace Y, h⟩)

def MPslots (u : SpaceTimeModel) : ℝ × Spatial := (u 0, MPspace u)

/-- Actual coordinate tensors on the punctured MP product. Their total
    extension by zero outside that product is never read by the root. -/
def MPmatrix {k : ℕ} (P : MPCenters k) (electromagnetic : Bool) : Cov2 := by
  classical
  exact fun Y i j =>
    if h : Y ∈ MPregion P then
      if electromagnetic then
        P.maxwell (MPchartPoint P h).2 (MPslots (eAxis i)) (MPslots (eAxis j))
      else P.metric (MPchartPoint P h) (MPslots (eAxis i)) (MPslots (eAxis j))
    else 0

def matrixBilinear (A : Matrix Ix4 Ix4 ℝ) (u v : SpaceTimeModel) : ℝ :=
  ∑ i, ∑ j, A i j * u i * v j

/-- Concrete MP branch; fields are read in the genuine Euclidean
    product chart and transformed by the same h. -/
def MatchesMPInAt (H : ClassificationInput (M:=M) (S:=S)) {k : ℕ}
    (P : MPCenters k) (scale θ : ℝ) (h : ChartDiffeo H.outside (MPregion P)) : Prop :=
  NormalizesAtEnd H scale ∧
  ∀ x ∈ H.outside,
    let J := mfderiv STModel STModel h.toFun x
    let y := h.toFun x
    let G := MPmatrix P false
    let F := MPmatrix P true
    J (scale • H.T x) = eAxis 0 ∧
    (∀ u v, H.g x u v = matrixBilinear (G y) (J u) (J v)) ∧
    ∀ u v, H.F x u v =
      Real.cos θ * matrixBilinear (F y) (J u) (J v) +
      Real.sin θ * matrixBilinear (hodgeTwo G F y) (J u) (J v)

def MatchesMPAt (H : ClassificationInput (M:=M) (S:=S)) {k : ℕ}
    (P : MPCenters k) (scale θ : ℝ) : Prop :=
  ∃ h : ChartDiffeo H.outside (MPregion P), MatchesMPInAt H P scale θ h

def MatchesMP (H : ClassificationInput (M:=M) (S:=S)) {k : ℕ}
    (P : MPCenters k) : Prop :=
  ∃ scale θ, MatchesMPAt H P scale θ

end
end EMClassification

/- Original definition block: KN_CLASSIFICATION_BRANCH. -/
namespace EMClassification
open Set Function
open scoped BigOperators Manifold ContDiff
noncomputable section

abbrev KNsky := Metric.sphere (0 : SpaceModel) 1
abbrev KNCarrier := ℝ × (ℝ × KNsky)
abbrev KNLocalModel :=
  RModel.prod (RModel.prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))))

def KNregion (p : KNParameters) : Set KNCarrier := {x | p.outerRadius < x.2.1}

theorem skyDot (x : KNsky) : spatialDot (fun i => x.val i) (fun i => x.val i) = 1 := by
  have hx : ‖x.val‖ = (1 : ℝ) := by
    have h := x.property
    change dist x.val (0 : SpaceModel) = (1 : ℝ) at h
    rwa [dist_zero_right] at h
  calc
    _ = ∑ i : Fin 3, (x.val i)^2 := by simp only [spatialDot, pow_two]
    _ = ‖x.val‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x.val).symm
    _ = 1 := by simp [hx]

def KNchartPoint (p : KNParameters) {x : KNCarrier} (hx : x ∈ KNregion p) : p.Point :=
  (x.1, ⟨x.2.1,hx⟩, ⟨fun i => x.2.2.val i, skyDot x.2.2⟩)

def KNslots (x : KNCarrier) (u : TangentSpace KNLocalModel x) : KNParameters.Slot :=
  (u.1, u.2.1, fun i =>
    (show SpaceModel from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) CutModel
      (fun n : KNsky => n.val) x.2.2 u.2.2) i)

def crossVolume (n v w : Spatial) : ℝ :=
  n 0*(v 1*w 2-v 2*w 1) + n 1*(v 2*w 0-v 0*w 2) + n 2*(v 0*w 1-v 1*w 0)

def productOrientation (x : KNCarrier)
    (B : SpaceTimeModel ≃L[ℝ] TangentSpace KNLocalModel x) : ℝ :=
  let b := fun i : Ix4 => KNslots x (B (eAxis i))
  ∑ σ : Equiv.Perm Ix4, (((Equiv.Perm.sign σ : ℤ) : ℝ)) *
    (b (σ 0)).1 * (b (σ 1)).2.1 *
      crossVolume (fun i => x.2.2.val i) (b (σ 2)).2.2 (b (σ 3)).2.2 / 2

def KNPointStar (p : KNParameters) (x : KNCarrier)
    (u v : TangentSpace KNLocalModel x) : ℝ := by
  classical
  exact
    if hx : x ∈ KNregion p then
      if e : ∃ B : SpaceTimeModel ≃L[ℝ] TangentSpace KNLocalModel x,
        0 < productOrientation x B then
        let B := Classical.choose e
        let z := KNchartPoint p hx
        let G : Cov2 := fun _ i j => p.metric z (KNslots x (B (eAxis i))) (KNslots x (B (eAxis j)))
        let F : Cov2 := fun _ i j => p.unitElectricRaw z (KNslots x (B (eAxis i))) (KNslots x (B (eAxis j)))
        matrixBilinear (hodgeTwo G F 0) (B.symm u) (B.symm v)
      else 0
    else 0

/-- Electric KN and a single common rotation. Smoothness and basis
    independence of KNPointStar are realization obligations. -/
def MatchesElectricKNAt {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H : ClassificationInput (M:=M) (S:=S)) (p : KNParameters) (scale θ : ℝ) : Prop :=
  p.magnetic = 0 ∧
  NormalizesAtEnd H scale ∧
  ∃ f : M → KNCarrier, ∃ h : KNCarrier → M,
    MapsTo h (KNregion p) H.outside ∧ LeftInvOn h f H.outside ∧ RightInvOn h f (KNregion p) ∧
    ContMDiffOn STModel KNLocalModel ∞ f H.outside ∧
    ContMDiffOn KNLocalModel STModel ∞ h (KNregion p) ∧
    ∀ x ∈ H.outside, ∃ hx : f x ∈ KNregion p,
      let J := mfderiv STModel KNLocalModel f x
      let y := f x
      let z := KNchartPoint p hx
      let electric := fun u v => p.unitElectricRaw z (KNslots y u) (KNslots y v)
      KNslots y (J (scale • H.T x)) = (1,0,0) ∧
      (∀ u v, H.g x u v = p.metric z (KNslots y (J u)) (KNslots y (J v))) ∧
      ∀ u v, H.F x u v = p.electric *
        (Real.cos θ * electric (J u) (J v) + Real.sin θ * KNPointStar p y (J u) (J v))

def MatchesElectricKN {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H : ClassificationInput (M:=M) (S:=S)) (p : KNParameters) : Prop :=
  ∃ scale θ, MatchesElectricKNAt H p scale θ

end
end EMClassification

#print axioms EMClassification.KNParameters.metric
#print axioms EMClassification.MPCenters.maxwell
#print axioms EMClassification.ActualOrientationOn
#print axioms EMClassification.MatchesMPInAt
#print axioms EMClassification.MatchesElectricKNAt
