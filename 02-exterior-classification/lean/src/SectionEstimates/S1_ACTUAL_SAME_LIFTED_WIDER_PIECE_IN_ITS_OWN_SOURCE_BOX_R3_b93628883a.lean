import TOD4_S1_ACTUAL_TWEAK_LAST_NATIVE_PHYSICAL_WIDER_PIECE_R7
import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- One genuine widened physical piece and its own inverse
projection chart in the separated thickening. The entire
piece, not only the two projected endpoints, lives in that
same source chart. -/
structure ActualS1LiftedNativeWiderPiece
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (π : X→M) (U : Set X) where
  box : OpenPartialHomeomorph X M
  sub : box.source⊆U
  read : EqOn π box box.source
  A : ActualS1NativeRegularWiderPiece H V ε box.target

namespace ActualS1LiftedNativeWiderPiece
variable {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x}
  {ε : ℝ} {π : X→M} {U : Set X}

def event (P : ActualS1LiftedNativeWiderPiece H V ε π U) (t : ℝ) : X := P.box.symm (P.A.event t)

def length (P : ActualS1LiftedNativeWiderPiece H V ε π U) : ℝ := P.A.trueLength

theorem actualS1_lifted_native_wider_piece_has_original_source_membership_and_read
    (P : ActualS1LiftedNativeWiderPiece H V ε π U) (t : ℝ) (T : t∈Icc (0:ℝ) 1) :
    P.event t∈P.box.source ∧ P.event t∈U ∧ π (P.event t)=P.A.event t := by
  have A : P.A.event t∈P.box.target := (P.A.inside t T).2
  have B : P.event t∈P.box.source := P.box.map_target A
  exact ⟨B,P.sub B,(P.read B).trans (P.box.right_inv A)⟩

/-- Perturbing the end in the *same source box* keeps its
start, physical arc and true length. It cannot select the
other separated label merely because the projection agrees. -/
theorem actualS1_same_lifted_piece_can_perturb_its_terminal_event_in_its_own_source_box
    (P : ActualS1LiftedNativeWiderPiece H V ε π U)
    (KT : ∀ x∈U,H.g (π x) (V (π x)) (V (π x))<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (η : ℝ) (η0 : 0<η) :
    ∀ᶠ y in 𝓝 (P.event 1),∃ Q : ActualS1LiftedNativeWiderPiece H V ε π U,
      Q.box=P.box ∧ Q.event 0=P.event 0 ∧ Q.event 1=y ∧ |Q.length-P.length|<η := by
  have pos (z : M) (Z : z∈P.box.target) : H.g z (V z) (V z)<0 := by
    let x := P.box.symm z
    have X : x∈P.box.source := P.box.map_target Z
    have Pz : π x=z := (P.read X).trans (P.box.right_inv Z)
    have J := KT x (P.sub X)
    rwa [Pz] at J
  have X := (P.actualS1_lifted_native_wider_piece_has_original_source_membership_and_read 1
    ⟨zero_le_one,le_rfl⟩).1
  have Y : P.box (P.event 1)=P.A.event 1 :=
    P.box.right_inv (P.A.inside 1 ⟨zero_le_one,le_rfl⟩).2
  have T : Tendsto P.box (𝓝 (P.event 1)) (𝓝 (P.A.event 1)) := by
    have H := (P.box.continuousOn.continuousAt (P.box.open_source.mem_nhds X)).tendsto
    rwa [Y] at H
  filter_upwards [T.eventually (P.A.actual_last_piece_replace_end_same_start_and_true_length
    P.box.open_target pos VS η η0),P.box.open_source.eventually_mem X] with y B Y
  obtain ⟨A,A₀,A₁,L⟩ := B
  let Q : ActualS1LiftedNativeWiderPiece H V ε π U := ⟨P.box,P.sub,P.read,A⟩
  refine ⟨Q,rfl,?_,?_,L⟩
  · change P.box.symm (A.event 0)=P.box.symm (P.A.event 0)
    rw [A₀]
  · change P.box.symm (A.event 1)=y
    rw [A₁,P.box.left_inv Y]

/-- Same true unit reparametrization paired with a continuous
source curve; clamp only outside the registered physical
duration. -/
theorem actualS1_lifted_native_piece_supplies_its_own_continuous_source_with_the_exact_unit_leg
    (P : ActualS1LiftedNativeWiderPiece H V ε π U) :
    ∃ (c : ℝ→M) (b : ℝ→X),0≤P.length ∧ Continuous b ∧
      b 0=P.event 0 ∧ b P.length=P.event 1 ∧
      MapsTo b (Icc (0:ℝ) P.length) U ∧
      EqOn (π∘b) c (Icc (0:ℝ) P.length) ∧
      ActualS1NativeUnitLegProperty H V ε P.box.target c P.length := by
  obtain ⟨c,d0,c0,c1,A⟩ := P.A.exists_same_physical_unit_leg
  let Q := Icc (0:ℝ) P.length
  let cl := actualS1FiniteArcClockClamp P.length d0
  let bc := fun t : Q=>P.box.symm (c t.val)
  have cc : ContinuousOn c Q := fun t T=>(A t T).2.1.continuousWithinAt
  have ct : MapsTo c Q P.box.target := fun t T=>(A t T).1
  have bcc : Continuous bc := continuousOn_iff_continuous_domRestrict.mp (P.box.continuousOn_symm.comp cc ct)
  let b := bc∘cl
  have E (t : ℝ) (T : t∈Q) : b t=P.box.symm (c t) := by
    exact congrArg bc (actualS1_finite_arc_clock_clamp_same_if_inside P.length d0 t T)
  refine ⟨c,b,d0,bcc.comp (actualS1_finite_arc_clock_clamp_lipschitz P.length d0).continuous,?_,?_,?_,?_,A⟩
  · rw [E 0 ⟨le_rfl,d0⟩,c0]
    rfl
  · rw [E P.length ⟨d0,le_rfl⟩]
    exact congrArg P.box.symm c1
  · intro t T
    rw [E t T]
    exact P.sub (P.box.map_target (ct T))
  · intro t T
    change π (b t)=c t
    rw [E t T,P.read (P.box.map_target (ct T)),P.box.right_inv (ct T)]

end ActualS1LiftedNativeWiderPiece
end
end EMClassification
#print axioms EMClassification.ActualS1LiftedNativeWiderPiece.actualS1_lifted_native_wider_piece_has_original_source_membership_and_read
#print axioms EMClassification.ActualS1LiftedNativeWiderPiece.actualS1_same_lifted_piece_can_perturb_its_terminal_event_in_its_own_source_box
#print axioms EMClassification.ActualS1LiftedNativeWiderPiece.actualS1_lifted_native_piece_supplies_its_own_continuous_source_with_the_exact_unit_leg
