import TOD2_REALIZATION_ACTUAL_FLOW_NATIVE_INTERTWINING_FIELDS_AND_GENERATOR_R2
import TOD2_REALIZATION_ACTUAL_FLOW_TRUE_COMPLETE_GENERATOR_FROM_JOINT_R3

/-! The stationary tensor is the already glued physical field,
after pulling through every genuine native chart. The equality
is read at the same points and with the actual differentials. -/
namespace EMClassification.ConverseGlue
open Set Function TopologicalSpace
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
local notation "E" => SpaceTimeModel
variable {Y I:Type*} {X:I→Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [∀i,TopologicalSpace (X i)] [∀i,ChartedSpace E (X i)]

theorem original_actual_stationary_covariant_tensor_from_its_exact_native_cover
    (f:∀i,X i→Y) (df:∀i x,MDifferentiableAt STModel STModel (f i) x)
    (cover:∀y: Y,∃i,∃x:X i,f i x=y)
    (A:∀i,StationaryFlow (X i)) (B:StationaryFlow Y)
    (Bs:ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Y=>B.eval z.1 z.2))
    (H:∀i t x,B.eval t (f i x)=f i ((A i).eval t x))
    (J:∀i,X i→E≃L[ℝ]E) (DJ:∀i x,(J i x).toContinuousLinearMap=mfderiv STModel STModel (f i) x)
    (g:∀i,MetricField (X i)) (G:MetricField Y)
    (R:∀i x u v,G (f i x) (J i x u) (J i x v)=g i x u v)
    (P:∀i,StationaryTensor (A i) (g i)) :
    StationaryTensor B G := by
  intro t
  have s : ContMDiff STModel STModel ∞ (B.eval t):=
    Bs.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨s,?_⟩
  intro y u v
  obtain ⟨i,x,rfl⟩:=cover y
  have dA (z:X i):MDifferentiableAt STModel STModel ((A i).eval t) z:=
    ((P i t).1.contMDiffAt).mdifferentiableAt (by simp)
  have dB (z:Y):MDifferentiableAt STModel STModel (B.eval t) z:=
    s.contMDiffAt.mdifferentiableAt (by simp)
  have Q:=original_actual_flow_intertwining_preserves_native_covariant_field
    (f i) (df i) (A i).eval B.eval t dA dB (H i t) (J i) (DJ i) (g i) G (R i)
    (fun z a b=>((P i t).2 z a b).symm) x u v
  exact Q.symm

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_stationary_covariant_tensor_from_its_exact_native_cover
