import CAUSAL
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-! Genuine spacetime and original hypersurface data used by the
classification statement. Work in progress, not a theorem proof. -/
namespace EMClassification
open Set Function Topology
open scoped Manifold
noncomputable section

abbrev SpaceModel := EuclideanSpace ℝ (Fin 3)
abbrev CutModel := 𝓘(ℝ, SpaceModel)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Smoothness of tensor components in actual charts, using the tangent
    derivative of the chart inverse on the coordinate open set. -/
def SmoothTwoTensor (B : MetricField M) : Prop :=
  ∀ x : M, let e := extChartAt STModel x
    ∀ u v : SpaceTimeModel,
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
        (fun z => B (e.symm z)
          (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm z u)
          (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm z v)) e.target

def IsAlternating (F : MetricField M) : Prop := ∀ x u, F x u u = 0

/-- Time orientation has a timelike tangent direction and the sign of
    its contraction distinguishes the two cones. -/
def FutureCausal (g : MetricField M) (V : (x : M) → TVec x)
    (x : M) (w : TVec x) : Prop :=
  g x w w ≤ 0 ∧ g x w (V x) < 0

def CausalPiece (g : MetricField M) (V : (x : M) → TVec x) (p q : M) : Prop :=
  ∃ c : ℝ → M, c 0 = p ∧ c 1 = q ∧
    ContinuousOn c (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureCausal g V (c t) (velocity c t)

def CausalReach (g : MetricField M) (V : (x : M) → TVec x) : M → M → Prop :=
  Relation.ReflTransGen (CausalPiece g V)

def Acausal (g : MetricField M) (V : (x : M) → TVec x) (S : Set M) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, CausalReach g V p q → p = q

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SpaceModel S]

def InducedMetric (g : MetricField M) (j : S → M)
    (x : S) (u v : TangentSpace CutModel x) : ℝ :=
  g (j x) (mfderiv CutModel STModel j x u) (mfderiv CutModel STModel j x v)

def Spacelike (g : MetricField M) (j : S → M) : Prop :=
  ∀ x u, u ≠ 0 → 0 < InducedMetric g j x u u

structure OriginalCut (g : MetricField M) (V : (x : M) → TVec x) where
  inclusion : S → M
  embedding : IsEmbedding inclusion
  smooth : ContMDiff CutModel STModel ((⊤ : ENat) : WithTop ENat) inclusion
  connected : IsConnected (range inclusion)
  acausal : Acausal g V (range inclusion)
  spacelike : Spacelike g inclusion

/-- Exact smooth flow and generator identity; `StationaryFlow` includes
    the action law at all real parameters, not just a local coordinate patch. -/
def Generates (φ : StationaryFlow M) (T : (x : M) → TVec x) : Prop :=
  ∀ x : M, ContMDiff RModel STModel ((⊤ : ENat) : WithTop ENat) (fun t : ℝ => φ.eval t x) ∧
    ∀ t : ℝ, velocity (fun s => φ.eval s x) t = T (φ.eval t x)

/-- Pullback equality for the actual bilinear tensor. Both metric and
    electromagnetic invariance use this same condition. -/
def PullsTwoTensor (f : M → M) (B C : MetricField M) : Prop :=
  ∀ x u v, B x u v = C (f x) (mfderiv STModel STModel f x u)
      (mfderiv STModel STModel f x v)

def StationaryTensor (φ : StationaryFlow M) (B : MetricField M) : Prop :=
  ∀ t : ℝ, ContMDiff STModel STModel ((⊤ : ENat) : WithTop ENat) (φ.eval t) ∧ PullsTwoTensor (φ.eval t) B B

end
end EMClassification

#print axioms EMClassification.InducedMetric
#print axioms EMClassification.OriginalCut
#print axioms EMClassification.StationaryTensor
