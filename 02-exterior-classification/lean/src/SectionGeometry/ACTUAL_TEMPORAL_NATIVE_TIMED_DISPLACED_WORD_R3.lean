import GEODESIC_FIELD_R3
import TOD4_S1_ACTUAL_TEMPORAL_DISPLACED_SAME_ARC_LENGTH_R3
import TOD4_S1_ACTUAL_TEMPORAL_VALUE_LOWER_SEMICONTINUOUS_R2

open Set Filter Function MeasureTheory Metric EMClassification.WedgeEdge
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A genuine time-windowed piece uses its physical duration.
No reparameterization of the speed floor, and no artificial
extension of the path outside the native chart are needed. -/
structure ActualS1TemporalTimedPiece (U : Set GeodesicState) where
  b : ℝ
  b0 : 0<b
  x : ℝ→SpaceTimeModel
  v : ℝ→SpaceTimeModel
  vC : ContinuousOn v (Icc (0:ℝ) b)
  jet : ∀ t∈Icc (0:ℝ) b,HasDerivAt x (v t) t
  phase : ∀ t∈Icc (0:ℝ) b,(x t,v t)∈U

def ActualS1TemporalTimedPiece.length {U : Set GeodesicState}
    (p : ActualS1TemporalTimedPiece U) (ρ : GeodesicState→ℝ) : ℝ :=
  ∫ t in (0:ℝ)..p.b,ρ (p.x t,p.v t)

theorem ActualS1TemporalTimedPiece.xC {U : Set GeodesicState}
    (p : ActualS1TemporalTimedPiece U) : ContinuousOn p.x (Icc (0:ℝ) p.b) :=
  fun t T=>(p.jet t T).continuousAt.continuousWithinAt

/-- A smoothed observation along the same actual parallel family
is one of the path pieces defining the old rough value, when the
real open widened phase contains its original displaced tangent. -/
def actualS1_displaced_auxiliary_parallel_path_piece
    (G : Cov2) (O : Set SpaceTimeModel) (E : GeodesicState→SpaceTimeModel)
    (W U : Set GeodesicState) (Wo : IsOpen W) (Es : ContDiffOn ℝ 1 E W)
    (Gc : ContinuousOn (chartGamma G) O)
    (r : ℝ) (r0 : 0<r) (x v : ℝ→SpaceTimeModel)
    (P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (VX : ∀ t∈Icc (0:ℝ) r,x t∈O)
    (xd : ∀ t∈Icc (0:ℝ) r,HasDerivAt x (v t) t)
    (vc : ContinuousOn v (Icc (0:ℝ) r))
    (pd : ∀ t∈Icc (0:ℝ) r,HasDerivAt P ((-chartGamma G (x t) (v t)).comp (P t)) t)
    (u : SpaceTimeModel) (T : ∀ t∈Icc (0:ℝ) r,(x t,P t u)∈W)
    (Arc : ∀ t∈Icc (0:ℝ) r,actualS1TemporalExpDisplacedPhase G E ((x t,v t),P t u)∈U) :
    ActualS1TemporalTimedPiece U :=
  let R := actualS1_native_exp_displaced_parallel_path_and_same_velocity G O E W Wo Es Gc
    r x v P VX xd vc pd u T
  ⟨r,r0,(fun t=>E (x t,P t u)),(fun t=>(actualS1TemporalExpDisplacedPhase G E ((x t,v t),P t u)).2),
    R.2.1,R.2.2,Arc⟩

inductive ActualS1TemporalTimedWord (U : Set GeodesicState) (ρ : GeodesicState→ℝ) :
    SpaceTimeModel→SpaceTimeModel→ℝ→Prop
  | empty (x : SpaceTimeModel) : ActualS1TemporalTimedWord U ρ x x 0
  | extend {a : SpaceTimeModel} {d : ℝ} (p : ActualS1TemporalTimedPiece U) :
      ActualS1TemporalTimedWord U ρ a (p.x 0) d→
      ActualS1TemporalTimedWord U ρ a (p.x p.b) (d+p.length ρ)

theorem ActualS1TemporalTimedWord.trans
    {U : Set GeodesicState} {ρ : GeodesicState→ℝ} {a b c : SpaceTimeModel} {u v : ℝ}
    (A : ActualS1TemporalTimedWord U ρ a b u)
    (B : ActualS1TemporalTimedWord U ρ b c v) :
    ActualS1TemporalTimedWord U ρ a c (u+v) := by
  induction B with
  | empty => simpa only [add_zero] using A
  | extend p _ IH =>
      rw [←add_assoc]
      exact ActualS1TemporalTimedWord.extend p IH

/-- Both endpoints are literally the original displaced observation,
and the time tag is the auxiliary length of exactly that arc. -/
theorem actualS1_same_timed_piece_yields_one_word
    {U : Set GeodesicState} (p : ActualS1TemporalTimedPiece U) (ρ : GeodesicState→ℝ) :
    ActualS1TemporalTimedWord U ρ (p.x 0) (p.x p.b) (p.length ρ) := by
  simpa only [zero_add] using
    ActualS1TemporalTimedWord.extend p (ActualS1TemporalTimedWord.empty (p.x 0))

theorem actualS1_timed_auxiliary_piece_length_is_at_least_half_clock
    {U : Set GeodesicState} (p : ActualS1TemporalTimedPiece U)
    (A : Cov2) (O : Set SpaceTimeModel) (Ac : ContinuousOn (chartB A) O)
    (X : ∀ t∈Icc (0:ℝ) p.b,p.x t∈O)
    (V : ∀ t∈Icc (0:ℝ) p.b,1/4<chartB A (p.x t) (p.v t) (p.v t)) :
    p.b/2≤p.length (fun z=>Real.sqrt (chartB A z.1 z.2 z.2)) :=
  actualS1_displaced_curve_same_auxiliary_length_grows_at_least_half A O Ac p.b p.b0.le
    p.x p.v p.xC p.vC X V

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_displaced_auxiliary_parallel_path_piece
#print axioms EMClassification.Tod4.ActualS1TemporalTimedWord.trans
#print axioms EMClassification.Tod4.actualS1_same_timed_piece_yields_one_word
#print axioms EMClassification.Tod4.actualS1_timed_auxiliary_piece_length_is_at_least_half_clock