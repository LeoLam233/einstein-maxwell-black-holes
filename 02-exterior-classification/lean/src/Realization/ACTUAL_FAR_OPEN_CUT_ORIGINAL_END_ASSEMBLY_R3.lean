import TOD2_REALIZATION_ACTUAL_ORIGINAL_CUT_FROM_NATIVE_TEMPORAL_GRAPH_R3
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Fill the original end fields on the exact far open subset of
one Euclidean cut. The fallback off that subset cannot enter any
jet, end tail, normal or classification predicate. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

def originalSameFarCutChart (U:Opens SpaceModel) (R:ℝ)
    (Q:∀x:SpaceModel,R<‖x‖→x∈U) (x₀:U) (x:SpaceModel) : U :=
  if h:R<‖x‖ then ⟨x,Q x h⟩ else x₀

theorem original_same_far_cutChart_embedding_and_exact_local_inverse
    (U:Opens SpaceModel) (R:ℝ) (Q:∀x:SpaceModel,R<‖x‖→x∈U) (x₀:U) :
    let f:=originalSameFarCutChart U R Q x₀
    let V:Set U:={x|R<‖x.val‖}
    IsOpen V∧
    MapsTo f {x:SpaceModel|R<‖x‖} V∧
    MapsTo (Subtype.val:U→SpaceModel) V {x:SpaceModel|R<‖x‖}∧
    LeftInvOn Subtype.val f {x:SpaceModel|R<‖x‖}∧
    RightInvOn Subtype.val f V∧
    ContMDiffOn CutModel CutModel ∞ f {x:SpaceModel|R<‖x‖}∧
    ContMDiffOn CutModel CutModel ∞ (Subtype.val:U→SpaceModel) V∧
    IsEmbedding (fun x:{x:SpaceModel//R<‖x‖}=>f x.val) := by
  intro f V
  let W:Set SpaceModel:={x|R<‖x‖}
  have Wo : IsOpen W:=isOpen_lt continuous_const continuous_norm
  have eq (x:SpaceModel) (X:x∈W) : f x=⟨x,Q x X⟩:=dite_eq_left X
  have F : ContMDiffOn CutModel CutModel ∞ f W:=by
    intro x X
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U f W x).mp
    apply contMDiffWithinAt_id.congr
    · intro y Y
      exact congrArg Subtype.val (eq y Y)
    · exact congrArg Subtype.val (eq x X)
  have E₀ : IsEmbedding (fun x:{x:SpaceModel//R<‖x‖}=>f x.val) := by
    have K : (fun x:{x:SpaceModel//R<‖x‖}=>(⟨x.val,Q x.val x.property⟩:U))=
        fun x=>f x.val:=funext (fun x=>(eq x.val x.property).symm)
    rw [←K]
    exact .of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal
  have S : ContMDiff CutModel CutModel ∞ (Subtype.val:U→SpaceModel):=
    contMDiff_subtype_val (I:=CutModel) (U:=U)
  refine ⟨Wo.preimage continuous_subtype_val,?_,fun x X=>X,?_,?_,F,S.contMDiffOn,E₀⟩
  · intro x X
    change R<‖(f x).val‖
    rw [eq x X]
    exact X
  · exact fun x X=>congrArg Subtype.val (eq x X)
  · intro x X
    exact (eq x.val X).trans (Subtype.ext rfl)

theorem original_actual_physical_end_on_same_euclidean_cut
    (U:Opens SpaceModel) (j:U→M) (J:IsEmbedding j) (Js:ContMDiff CutModel STModel ∞ j)
    (g:MetricField M) (V:(x:M)→TVec x)
    (R α:ℝ) (R₀:0<R) (Q:∀x:SpaceModel,R<‖x‖→x∈U) (x₀:U)
    (n:(x:SpaceModel)→TVec (j (originalSameFarCutChart U R Q x₀ x)))
    (N:IsFutureUnitNormal g V (j∘originalSameFarCutChart U R Q x₀) n {x|R<‖x‖})
    (A:AFFalloff R α (endH g (j∘originalSameFarCutChart U R Q x₀))
      (endK g (j∘originalSameFarCutChart U R Q x₀) n)) :
    ∃E₀:OriginalAsymptoticEnd g V j,
      E₀.ι=j∘originalSameFarCutChart U R Q x₀∧E₀.R₀=R∧E₀.exponent=α := by
  let f:=originalSameFarCutChart U R Q x₀
  obtain ⟨So,To,Back,L,B,C,D,Emb⟩:=original_same_far_cutChart_embedding_and_exact_local_inverse U R Q x₀
  exact ⟨{ ι:=j∘f
           R₀:=R
           R₀_pos:=R₀
           embedded:=J.comp Emb
           smooth:=Js.comp_contMDiffOn C
           site:={x|R<‖x.val‖}
           site_open:=So
           cutChart:=f
           cutChartInverse:=Subtype.val
           chartTo:=To
           chartInv:=Back
           chartLeft:=L
           chartRight:=B
           chartSmooth:=C
           chartInverseSmooth:=D
           sameCut:=fun _ _=>rfl
           normal:=n
           normal_actual:=N
           exponent:=α
           af:=A },rfl,rfl,rfl⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_same_far_cutChart_embedding_and_exact_local_inverse
#print axioms EMClassification.ConverseGlue.original_actual_physical_end_on_same_euclidean_cut
