import EINSTEIN_MAXWELL
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Instances.Real

/- Original definition block: SOURCE_SIGNS. -/
namespace EMClassification
open Set Function Topology
open scoped BigOperators Manifold
noncomputable section

abbrev Ix3 := Fin 3

/-- The actual pullback through a chosen manifold chart. -/
def coordTensor {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (B : MetricField M) (p : M) : Cov2 :=
  fun x i j =>
    let e := extChartAt STModel p
    let J := mfderiv STModel STModel e.symm x
    B (e.symm x) (J (eAxis i)) (J (eAxis j))

def PhysicalEquations {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (g F : MetricField M) : Prop :=
  ∀ p : M, ∀ x ∈ (extChartAt STModel p).target,
    EinsteinMaxwellAt (coordTensor g p) (coordTensor F p) x

def DerivativeFalloff (R exponent : ℝ) (k : ℕ) (f : SpaceModel → ℝ) : Prop :=
  ∃ C > 0, ∀ X : SpaceModel, R < ‖X‖ → ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j f X‖ ≤ C * ‖X‖ ^ (-exponent - (j : ℝ))

abbrev SpatialCov2 := SpaceModel → Matrix Ix3 Ix3 ℝ

/-- Numerical AF estimates in the specified original Euclidean end
    labels, not an invariant bound after choosing a different end. -/
def AFFalloff (R α : ℝ) (h K : SpatialCov2) : Prop :=
  0 < α ∧
  (∀ i j, DerivativeFalloff R α 2 (fun X => h X i j - (if i=j then 1 else 0))) ∧
  ∀ i j, DerivativeFalloff R (1+α) 1 (fun X => K X i j)

end
end EMClassification

/- Original definition block: GLOBAL_HYPERBOLICITY. -/
namespace EMClassification
open Set Function
open scoped Manifold
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Restrict every causal curve piece, including all endpoints, to the
    actual open exterior. This is not ambient causal reach by assumption. -/
def CausalPieceIn (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p q : D) : Prop :=
  ∃ c : ℝ → M, c 0 = p.val ∧ c 1 = q.val ∧
    MapsTo c (Icc (0 : ℝ) 1) D ∧ ContinuousOn c (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureCausal g V (c t) (velocity c t)

def CausalIn (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) : D → D → Prop := Relation.ReflTransGen (CausalPieceIn g V D)

/-- A causally convex neighborhood in the relative exterior. -/
def IsCausallyConvexIn (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (N : Set D) : Prop :=
  ∀ p ∈ N, ∀ q ∈ N, ∀ r : D, CausalIn g V D p r → CausalIn g V D r q → r ∈ N

def StronglyCausalOn (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) : Prop :=
  ∀ p : D, ∀ U : Set D, IsOpen U → p ∈ U →
    ∃ N : Set D, IsOpen N ∧ p ∈ N ∧ N ⊆ U ∧ IsCausallyConvexIn g V D N

def GlobalHyperbolicityOn (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) : Prop :=
  StronglyCausalOn g V D ∧
    ∀ p q : D, IsCompact {r : D | CausalIn g V D p r ∧ CausalIn g V D r q}

end
end EMClassification

/- Original definition block: ORBIT_ENDS. -/
/-! Literal stationary orbit space and its topological ends. No orbit
regularity or finiteness is assumed by these definitions. -/
namespace EMClassification
open Set Function
open scoped Manifold
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- A given flow leaves the actual physical domain invariant. -/
def Invariant (φ : StationaryFlow M) (D : Set M) : Prop :=
  ∀ t : ℝ, MapsTo (φ.eval t) D D

def orbitSetoid (φ : StationaryFlow M) (D : Set M) : Setoid D where
  r := fun x y => ∃ t : ℝ, φ.eval t x.val = y.val
  iseqv := by
    constructor
    · intro x
      exact ⟨0, φ.zero x.val⟩
    · rintro x y ⟨t,h⟩
      refine ⟨-t, ?_⟩
      rw [←h, ←φ.add, neg_add_cancel, φ.zero]
    · rintro x y z ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨t+s, by rw [φ.add, hs, ht]⟩

abbrev OrbitSpace (φ : StationaryFlow M) (D : Set M) :=
  Quotient (orbitSetoid φ D)

/-- The orbit topology is the final topology of the actual quotient map. -/
instance orbitTopology (φ : StationaryFlow M) (D : Set M) :
    TopologicalSpace (OrbitSpace φ D) :=
  TopologicalSpace.coinduced (Quotient.mk (orbitSetoid φ D)) inferInstance

/-- Inverse system of connected components of all compact complements.
    There is no exhaustion parameter chosen before defining the ends. -/
structure TopologicalEnd (X : Type*) [TopologicalSpace X] where
  side : {K : Set X // IsCompact K} → Set X
  component : ∀ K, ∃ x ∈ K.valᶜ, side K = connectedComponentIn K.valᶜ x
  compatible : ∀ K L, K.val ⊆ L.val → side L ⊆ side K

/-- Proving that the distinguished original AF spatial end gives such
    an end is a theorem obligation, not a freely chosen label. -/
def IsDistinguishedOrbitEnd (φ : StationaryFlow M) (D : Set M)
    (endMap : SpaceModel → M) (e : TopologicalEnd (OrbitSpace φ D)) : Prop :=
  ∀ K, ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
    ∃ hx : endMap x ∈ D, Quotient.mk (orbitSetoid φ D) ⟨endMap x,hx⟩ ∈ e.side K

abbrev InnerEnds (φ : StationaryFlow M) (D : Set M)
    (out : TopologicalEnd (OrbitSpace φ D)) :=
  {e : TopologicalEnd (OrbitSpace φ D) // e ≠ out}

end
end EMClassification

/- Original definition block: ORIGINAL_END. -/
namespace EMClassification
open Set Function Topology
open scoped BigOperators Manifold ContDiff
noncomputable section

/-- A local coordinate description of the second fundamental form, with
    K=g(∇n,·). The argument v is the actual curve/slice coordinate map. -/
def embeddingVelocity (v : SpaceModel → SpaceTimeModel) (x : SpaceModel) (i : Ix3) :
    SpaceTimeModel :=
  fderiv ℝ v x (WithLp.toLp 2 (fun j => if i=j then 1 else 0))

def embeddingAcceleration (g : Cov2) (v : SpaceModel → SpaceTimeModel)
    (x : SpaceModel) (i j : Ix3) (a : Ix4) : ℝ :=
  fderiv ℝ (fun X => embeddingVelocity v X j a) x
    (WithLp.toLp 2 (fun k => if i=k then 1 else 0)) +
      ∑ p, ∑ q, christoffel g (v x) a p q *
        embeddingVelocity v x i p * embeddingVelocity v x j q

def inducedCoord (g : Cov2) (v : SpaceModel → SpaceTimeModel) : SpatialCov2 :=
  fun x i j => ∑ a, ∑ b, g (v x) a b *
    embeddingVelocity v x i a * embeddingVelocity v x j b

def secondCoord (g : Cov2) (v : SpaceModel → SpaceTimeModel)
    (n : SpaceModel → SpaceTimeModel) : SpatialCov2 :=
  fun x i j => -(∑ a, ∑ b, g (v x) a b * n x a *
    embeddingAcceleration g v x i j b)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The normal is linked to the genuine end immersion, not an arbitrary
    array used when checking its AF estimates. -/
def IsFutureUnitNormal (g : MetricField M) (V : (x : M) → TVec x)
    (ι : SpaceModel → M) (n : (x : SpaceModel) → TVec (ι x)) (O : Set SpaceModel) : Prop :=
  ∀ x ∈ O,
    g (ι x) (n x) (n x) = -1 ∧ FutureTimelike g V (ι x) (n x) ∧
    ∀ v : SpaceModel, g (ι x) (n x) (mfderiv CutModel STModel ι x v) = 0

/-- AF data at a point, computed in the actual local ambient chart,
    using its derivative applied to the common geometric normal. -/
def endH (g : MetricField M) (ι : SpaceModel → M) : SpatialCov2 :=
  fun x i j =>
    let p := ι x
    inducedCoord (coordTensor g p) ((extChartAt STModel p) ∘ ι) x i j

def endK (g : MetricField M) (ι : SpaceModel → M)
    (n : (x : SpaceModel) → TVec (ι x)) : SpatialCov2 :=
  fun x i j =>
    let p := ι x
    let e := extChartAt STModel p
    let nq := mfderiv STModel STModel e p (n x)
    secondCoord (coordTensor g p) (e ∘ ι) (fun _ => nq) x i j

/-- The original end is a smooth embedded copy of the outside of a
    Euclidean ball on the same hypersurface. It keeps its original labels. -/
structure OriginalAsymptoticEnd (g : MetricField M) (V : (x : M) → TVec x)
    {S : Type*} [TopologicalSpace S] [ChartedSpace SpaceModel S]
    (j : S → M) where
  ι : SpaceModel → M
  R₀ : ℝ
  R₀_pos : 0 < R₀
  embedded : IsEmbedding (fun x : {x : SpaceModel // R₀ < ‖x‖} => ι x.val)
  smooth : ContMDiffOn CutModel STModel ∞ ι {x | R₀ < ‖x‖}
  site : Set S
  site_open : IsOpen site
  cutChart : SpaceModel → S
  cutChartInverse : S → SpaceModel
  chartTo : MapsTo cutChart {x | R₀ < ‖x‖} site
  chartInv : MapsTo cutChartInverse site {x | R₀ < ‖x‖}
  chartLeft : LeftInvOn cutChartInverse cutChart {x | R₀ < ‖x‖}
  chartRight : RightInvOn cutChartInverse cutChart site
  chartSmooth : ContMDiffOn CutModel CutModel ∞ cutChart {x | R₀ < ‖x‖}
  chartInverseSmooth : ContMDiffOn CutModel CutModel ∞ cutChartInverse site
  sameCut : EqOn ι (j ∘ cutChart) {x | R₀ < ‖x‖}
  normal : (x : SpaceModel) → TVec (ι x)
  normal_actual : IsFutureUnitNormal g V ι normal {x | R₀ < ‖x‖}
  exponent : ℝ
  af : AFFalloff R₀ exponent (endH g ι) (endK g ι normal)

end
end EMClassification

/- Original definition block: ORIGINAL_HYPOTHESES. -/
namespace EMClassification
open Set Function
open scoped Manifold ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SpaceModel S]

def ContinuousDirection (T : (x : M) → TVec x) : Prop :=
  ∀ p : M, let e := extChartAt STModel p
    ContinuousOn (fun z =>
      mfderiv STModel STModel e (e.symm z) (T (e.symm z))) e.target

/-- Hypotheses of the original exterior problem. Neither a smooth
    ambient horizon nor a proper stationary orbit quotient is supplied. -/
structure ClassificationInput [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] where
  hausdorff : T2Space M
  secondCountable : SecondCountableTopology M
  g : MetricField M
  F : MetricField M
  g_smooth : SmoothTwoTensor g
  F_smooth : SmoothTwoTensor F
  lorentz : LorentzSignature g
  F_alt : IsAlternating F
  timeDirection : (x : M) → TVec x
  direction_continuous : ContinuousDirection timeDirection
  timelike_direction : ∀ x, g x (timeDirection x) (timeDirection x) < 0
  T : (x : M) → TVec x
  flow : StationaryFlow M
  flow_smooth : ContMDiff (RModel.prod STModel) STModel ∞
    (fun (p : ℝ × M) => flow.eval p.1 p.2)
  complete_generator : Generates flow T
  metric_stationary : StationaryTensor flow g
  field_stationary : StationaryTensor flow F
  equations : PhysicalEquations g F
  cut : OriginalCut (S := S) g timeDirection
  selectedEnd : OriginalAsymptoticEnd g timeDirection cut.inclusion
  R : ℝ
  beyond_original_radius : selectedEnd.R₀ < R
  future_tail : ∀ x : SpaceModel, R < ‖x‖ → FutureTimelike g timeDirection (selectedEnd.ι x) (T (selectedEnd.ι x))
  closure_with_boundary : Nonempty (ChartedSpace (EuclideanHalfSpace 3)
    {p : M // p ∈ closure (range cut.inclusion)})
  compact_part : Set M
  compact_part_compact : IsCompact compact_part
  endCount : ℕ
  finiteEnds : Fin endCount → OriginalAsymptoticEnd g timeDirection cut.inclusion
  cover_closure : closure (range cut.inclusion) =
    compact_part ∪ ⋃ i, endTail (finiteEnds i).ι (finiteEnds i).R₀
  end_tails_disjoint : Pairwise fun i j =>
    Disjoint (endTail (finiteEnds i).ι (finiteEnds i).R₀)
      (endTail (finiteEnds j).ι (finiteEnds j).R₀)
  globally_hyperbolic : GlobalHyperbolicityOn g timeDirection
    (DInfinity g timeDirection flow selectedEnd.ι R)
  horizon_nonempty : (frontier (DInfinity g timeDirection flow selectedEnd.ι R)).Nonempty
  slice_edge_exterior : Disjoint (sliceEdge (range cut.inclusion))
    (DInfinity g timeDirection flow selectedEnd.ι R)

abbrev ClassificationInput.outside [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] (H : ClassificationInput (M:=M) (S:=S)) :=
  DInfinity H.g H.timeDirection H.flow H.selectedEnd.ι H.R

end
end EMClassification

#print axioms EMClassification.PhysicalEquations
#print axioms EMClassification.AFFalloff
#print axioms EMClassification.OriginalAsymptoticEnd
#print axioms EMClassification.GlobalHyperbolicityOn
#print axioms EMClassification.orbitSetoid
#print axioms EMClassification.TopologicalEnd
#print axioms EMClassification.ClassificationInput
