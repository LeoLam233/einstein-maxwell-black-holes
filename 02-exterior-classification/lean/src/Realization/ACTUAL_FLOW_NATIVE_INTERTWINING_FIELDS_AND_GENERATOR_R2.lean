import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_INVERSE_ON_WHOLE_TRUE_RANGE_R3

/-! A true smooth flow and its generator intertwine with an
actual installed embedding through the genuine derivative.
This transports both original stationary fields, not just
their scalar coefficients in an auxiliary parameterization. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace E Y]

theorem original_actual_flow_intertwining_pushes_same_derivative
    (f:X→Y) (df:∀x,MDifferentiableAt STModel STModel f x)
    (A:ℝ→X→X) (B:ℝ→Y→Y) (t:ℝ)
    (dA:∀x,MDifferentiableAt STModel STModel (A t) x)
    (dB:∀y,MDifferentiableAt STModel STModel (B t) y)
    (H:∀x,B t (f x)=f (A t x))
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (x:X) (u:TVec x) :
    (show E from mfderiv STModel STModel (B t) (f x) (J x u))=
      J (A t x) (mfderiv STModel STModel (A t) x u) := by
  have w (x:X) (u:E) : J x u=mfderiv STModel STModel f x u :=
    congrArg (fun L:E→L[ℝ]E=>L u) (DJ x)
  have K : (B t∘f)=f∘(A t) := funext H
  have J0 := congrArg (fun F:X→Y=>(show E from mfderiv STModel STModel F x u)) K
  have lhs := mfderiv_comp_apply x (dB (f x)) (df x) u
  have rhs := mfderiv_comp_apply x (df (A t x)) (dA x) u
  change (show E from mfderiv STModel STModel (B t∘f) x u)=
    (show E from mfderiv STModel STModel (B t) (f x) (mfderiv STModel STModel f x u)) at lhs
  change (show E from mfderiv STModel STModel (f∘A t) x u)=
    (show E from mfderiv STModel STModel f (A t x) (mfderiv STModel STModel (A t) x u)) at rhs
  exact (congrArg (fun v:E=>(show E from mfderiv STModel STModel (B t) (f x) v)) (w x u)).trans
    (lhs.symm.trans (J0.trans (rhs.trans (w (A t x) _).symm)))

theorem original_actual_flow_intertwining_pushes_same_time_generator
    (f:X→Y) (df:∀x,MDifferentiableAt STModel STModel f x)
    (A:ℝ→X→X) (B:ℝ→Y→Y)
    (dA:∀x,MDifferentiableAt RModel STModel (fun t:ℝ=>A t x) 0)
    (a0:∀x,A 0 x=x) (H:∀t x,B t (f x)=f (A t x))
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (x:X) :
    (velocity (fun t:ℝ=>B t (f x)) 0:E) = J x (velocity (fun t:ℝ=>A t x) 0) := by
  have EQ : (fun t:ℝ=>B t (f x))=f∘(fun t:ℝ=>A t x) := funext (fun t=>H t x)
  have D := mfderiv_comp_apply_of_eq (0:ℝ) (df x) (dA x) (a0 x) (show TangentSpace RModel (0:ℝ) from (1:ℝ))
  have W := congrArg (fun F:ℝ→Y=>(velocity F 0:E)) EQ
  exact W.trans (D.trans (congrArg (fun L:E→L[ℝ]E=>L (velocity (fun t:ℝ=>A t x) 0)) (DJ x)).symm)

theorem original_actual_flow_intertwining_preserves_native_covariant_field
    (f:X→Y) (df:∀x,MDifferentiableAt STModel STModel f x)
    (A:ℝ→X→X) (B:ℝ→Y→Y) (t:ℝ)
    (dA:∀x,MDifferentiableAt STModel STModel (A t) x)
    (dB:∀y,MDifferentiableAt STModel STModel (B t) y)
    (H:∀x,B t (f x)=f (A t x))
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (g:MetricField X) (G:MetricField Y) (R:∀x u v,G (f x) (J x u) (J x v)=g x u v)
    (S:∀x u v,g (A t x) (mfderiv STModel STModel (A t) x u)
      (mfderiv STModel STModel (A t) x v)=g x u v) :
    ∀x (u v:TVec (f x)),G (B t (f x)) (mfderiv STModel STModel (B t) (f x) u)
      (mfderiv STModel STModel (B t) (f x) v)=G (f x) u v := by
  intro x u v
  let U:TVec x:=(J x).symm u
  let V:TVec x:=(J x).symm v
  have EU:J x U=u:=(J x).apply_symm_apply u
  have EV:J x V=v:=(J x).apply_symm_apply v
  rw [←EU,←EV]
  have d (w:TVec x) := original_actual_flow_intertwining_pushes_same_derivative f df A B t dA dB H J DJ x w
  have G₀ := congrArg₂ (fun a b:E=>G (B t (f x)) a b) (d U) (d V)
  refine G₀.trans ?_
  rw [H]
  let a : E:=mfderiv STModel STModel (A t) x U
  let b : E:=mfderiv STModel STModel (A t) x V
  change G (f (A t x)) (J (A t x) a) (J (A t x) b)=G (f x) (J x U) (J x V)
  exact (R (A t x) a b).trans ((S x U V).trans (R x U V).symm)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_flow_intertwining_pushes_same_derivative
#print axioms EMClassification.ConverseGlue.original_actual_flow_intertwining_pushes_same_time_generator
#print axioms EMClassification.ConverseGlue.original_actual_flow_intertwining_preserves_native_covariant_field
