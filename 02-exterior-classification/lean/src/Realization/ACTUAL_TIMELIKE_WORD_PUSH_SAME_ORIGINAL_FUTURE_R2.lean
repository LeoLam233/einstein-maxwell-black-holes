import TOD2_REALIZATION_ACTUAL_FLOW_NATIVE_INTERTWINING_FIELDS_AND_GENERATOR_R2
import TOD2_REALIZATION_ACTUAL_DOC_AND_FUTURE_HORIZON_FROM_INGOING_EXTERIOR_R3

/-! Truly push an original finite timelike word across the actual
physical exterior inclusion, taking the real manifold derivative. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel
variable {X M:Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace E X] [ChartedSpace E M]

theorem original_actual_timelike_word_push_same_native_lorentz_future
    (f:X→M) (fc:Continuous f) (fd:∀x,MDifferentiableAt STModel STModel f x)
    (g:MetricField X) (G:MetricField M) (v:(x:X)→TVec x) (V:(x:M)→TVec x)
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (R:∀x u w,G (f x) (J x u) (J x w)=g x u w)
    (orient:∀x u,FutureCausal G V (f x) (J x u)↔FutureCausal g v x u)
    {p q:X} (C:Chronological g v p q) :
    Chronological G V (f p) (f q) := by
  have step (a b:X) (H:TimelikePiece g v a b) : TimelikePiece G V (f a) (f b) := by
    obtain ⟨γ,γ0,γ1,Cγ,Dγ⟩:=H
    refine ⟨f∘γ,congrArg f γ0,congrArg f γ1,fc.comp_continuousOn Cγ,fun t T=>?_⟩
    obtain ⟨dγ,hg⟩:=Dγ t T
    have A := mfderiv_comp_apply t (fd (γ t)) dγ (show TangentSpace RModel t from (1:ℝ))
    have d : (show E from velocity (f∘γ) t)=J (γ t) (velocity γ t) :=
      A.trans ((congrArg (fun A:E→L[ℝ]E=>A (velocity γ t)) (DJ (γ t))).symm)
    have Cf := (orient (γ t) (velocity γ t)).mpr ⟨hg.1.le,hg.2⟩
    refine ⟨(fd (γ t)).comp t dγ,?_⟩
    change G (f (γ t)) (velocity (f∘γ) t) (velocity (f∘γ) t)<0∧
      G (f (γ t)) (velocity (f∘γ) t) (V (f (γ t)))<0
    have P₀ := congrArg₂ (fun a b:E=>G (f (γ t)) a b) d d
    have P₁ := congrArg (fun a:E=>G (f (γ t)) a (V (f (γ t)))) d
    exact ⟨P₀.trans_lt ((R (γ t) (velocity γ t) (velocity γ t)).trans_lt hg.1),P₁.trans_lt Cf.2⟩
  induction C with
  | single h => exact Relation.TransGen.single (step _ _ h)
  | tail _ h ih => exact ih.tail (step _ _ h)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_timelike_word_push_same_native_lorentz_future
