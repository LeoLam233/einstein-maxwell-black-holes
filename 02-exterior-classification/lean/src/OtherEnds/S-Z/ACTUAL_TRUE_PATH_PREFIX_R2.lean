import TOD6_HORIZON_GENERATOR_TUBE_LIFT_UNIQUENESS
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- The exact prefix lift, with one genuinely selected initial label. -/
structure OtherEndActualPathPrefix (π : X → Y) (P : ℝ → Y) (x : X) (a b : ℝ) where
  lift : ℝ → X
  initial : lift a = x
  cont : ContinuousOn lift (Icc a b)
  read : ∀ t ∈ Icc a b, π (lift t) = P t

def OtherEndActualPathPrefix.restrict {π : X → Y} {P : ℝ → Y} {x : X} {a b c : ℝ}
    (A : OtherEndActualPathPrefix π P x a b) (hc : c ≤ b) :
    OtherEndActualPathPrefix π P x a c where
  lift := A.lift
  initial := A.initial
  cont := A.cont.mono (Icc_subset_Icc le_rfl hc)
  read := fun t ht => A.read t (Icc_subset_Icc le_rfl hc ht)

omit [TopologicalSpace Y] in theorem other_end_actual_prefix_agreement_on_smaller_true_interval
    (π : X → Y) (P : ℝ → Y) (x : X) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hLocal : ∀ q : X, ∃ U ∈ 𝓝 q, InjOn π U)
    (A : OtherEndActualPathPrefix π P x a b) (B : OtherEndActualPathPrefix π P x a c) :
    EqOn A.lift B.lift (Icc a b) := by
  let I := ↥(Icc a b)
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let i : I := ⟨a,⟨le_rfl,hab⟩⟩
  let f : I → X := fun t => A.lift t
  let g : I → X := fun t => B.lift t
  have hF : Continuous f := continuousOn_iff_continuous_domRestrict.mp A.cont
  have hG : Continuous g := continuousOn_iff_continuous_domRestrict.mp (B.restrict hbc).cont
  have hSame : π ∘ f = π ∘ g := by
    funext t
    exact (A.read t t.2).trans (B.read t (Icc_subset_Icc le_rfl hbc t.2)).symm
  have hX : f i = g i := A.initial.trans B.initial.symm
  have hEq := horizon_generator_lift_unique_on_connected_domain π hLocal f g hF hG hSame hX
  exact fun t ht => congrFun hEq ⟨t,ht⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_prefix_agreement_on_smaller_true_interval