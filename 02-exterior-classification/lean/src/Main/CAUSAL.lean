import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Concrete chronological domain for the pinned classification theorem.
This draft is not yet a checked declaration. -/
namespace EMClassification
open Set Function
open scoped Manifold
noncomputable section

abbrev SpaceTimeModel := EuclideanSpace ℝ (Fin 4)
abbrev STModel := 𝓘(ℝ, SpaceTimeModel)
abbrev RModel := 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

abbrev TVec (x : M) := TangentSpace STModel x
abbrev MetricField (M : Type*) [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] :=
  (x : M) → TVec x →L[ℝ] TVec x →L[ℝ] ℝ

/-- Signature is specified in each actual tangent fiber, with one minus direction. -/
def LorentzSignature (g : MetricField M) : Prop :=
  ∀ x, ∃ A : TVec x ≃L[ℝ] SpaceTimeModel, ∀ u v,
    g x u v = -(A u 0 * A v 0) + ∑ i : Fin 3, A u i.succ * A v i.succ

/-- Orientation of the time cone uses a timelike tangent field, not a
    timelike stationary vector on the whole exterior. -/
def FutureTimelike (g : MetricField M) (V : (x : M) → TVec x)
    (x : M) (w : TVec x) : Prop :=
  g x w w < 0 ∧ g x w (V x) < 0

def velocity (c : ℝ → M) (t : ℝ) : TVec (c t) :=
  mfderiv RModel STModel c t (show Real from 1)

/-- A finite concatenation of smooth timelike pieces. No differentiability
    across a join is assumed. Each piece has actual time-oriented velocity. -/
def TimelikePiece (g : MetricField M) (V : (x : M) → TVec x) (p q : M) : Prop :=
  ∃ c : ℝ → M, c 0 = p ∧ c 1 = q ∧
    ContinuousOn c (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureTimelike g V (c t) (velocity c t)

def Chronological (g : MetricField M) (V : (x : M) → TVec x) : M → M → Prop :=
  Relation.TransGen (TimelikePiece g V)

def chronoFuture (g : MetricField M) (V : (x : M) → TVec x) (A : Set M) : Set M :=
  {q | ∃ p ∈ A, Chronological g V p q}

def chronoPast (g : MetricField M) (V : (x : M) → TVec x) (A : Set M) : Set M :=
  {p | ∃ q ∈ A, Chronological g V p q}

/-- The flow is a genuine global action of ℝ by maps of the spacetime;
    smoothness and differentiation into the Killing field are separate
    conditions on this same action rather than an unrelated chart. -/
structure StationaryFlow (M : Type*) where
  eval : ℝ → M → M
  zero : ∀ x, eval 0 x = x
  add : ∀ s t x, eval (s+t) x = eval s (eval t x)

def saturation (φ : StationaryFlow M) (E : Set M) : Set M :=
  {x | ∃ t : ℝ, ∃ y ∈ E, φ.eval t y = x}

def DOC (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (E : Set M) : Set M :=
  chronoPast g V (saturation φ E) ∩ chronoFuture g V (saturation φ E)

def endTail (endMap : EuclideanSpace ℝ (Fin 3) → M) (R : ℝ) : Set M :=
  endMap '' {y | R < ‖y‖}

def DInfinity (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (endMap : EuclideanSpace ℝ (Fin 3) → M) (R : ℝ) : Set M :=
  DOC g V φ (endTail endMap R)

/-- The original cut may extend outside the DOC; its edge is the literal
    ambient topological closure minus its interior hypersurface image. -/
def sliceEdge (S : Set M) : Set M := closure S \ S

theorem chronological_trans (g : MetricField M) (V : (x : M) → TVec x)
    {x y z : M} (hxy : Chronological g V x y) (hyz : Chronological g V y z) :
    Chronological g V x z := hxy.trans hyz

theorem DOC_mono (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) {E F : Set M} (hEF : E ⊆ F) :
    DOC g V φ E ⊆ DOC g V φ F := by
  rintro x ⟨⟨p, ⟨t,y,hy,hp⟩,xp⟩, ⟨q, ⟨s,w,hw,hq⟩,qx⟩⟩
  exact ⟨⟨p, ⟨t,y,hEF hy,hp⟩,xp⟩, ⟨q, ⟨s,w,hEF hw,hq⟩,qx⟩⟩

end
end EMClassification

#print axioms EMClassification.chronological_trans
#print axioms EMClassification.DOC_mono
