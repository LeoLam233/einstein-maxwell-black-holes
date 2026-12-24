import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane
    {X E Z:Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Z] [Zero Z] (F:E≃ₜZ)
    (B:Set E)(C:Set X)(bo:IsOpen B)(co:IsOpen C)(i:B≃ₜC)(x:C):
    ∃T:OpenPartialHomeomorph X Z,T.source=C ∧ T.target=F '' B ∧ x.val∈T.source ∧
      (∀y:B,T (i y).val=F y.val) ∧ (∀q:C,T q.val=F (i.symm q).val) ∧
      ∀y:B,T.symm (F y.val)=(i y).val:=by
  classical
  let U:Set Z:=F.symm ⁻¹' B
  have uo:IsOpen U:=bo.preimage F.symm.continuous
  have eq:U=F '' B:=by
    ext z;constructor
    · intro h;exact ⟨F.symm z,h,F.apply_symm_apply _⟩
    · rintro ⟨y,hy,rfl⟩;change F.symm (F y)∈B;rw [F.symm_apply_apply];exact hy
  let R:=fun q:X=>if h:q∈C then F (i.symm ⟨q,h⟩).val else (0:Z)
  let Q:=fun z:Z=>if h:F.symm z∈B then (i ⟨F.symm z,h⟩).val else x.val
  have inC(q:C):R q.val=F (i.symm q).val:=by simp only [R,dite_eq_left q.property]
  have inU(z:U):Q z.val=(i ⟨F.symm z.val,z.property⟩).val:=by
    have hz:F.symm z.val∈B:=z.property
    exact dite_eq_left hz
  have inv(q:C):Q (R q.val)=q.val:=by
    rw [inC]
    have sy:F.symm (F (i.symm q).val)=(i.symm q).val:=F.symm_apply_apply _
    have h:F.symm (F (i.symm q).val)∈B:=sy.symm ▸ (i.symm q).property
    rw [show Q (F (i.symm q).val)=(i ⟨_,h⟩).val from dite_eq_left h]
    have a:(⟨_,h⟩:B)=i.symm q:=Subtype.ext sy
    rw [a,i.apply_symm_apply]
  have extR:ContinuousOn R C:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have e:C.domRestrict R=(fun q:C=>F (i.symm q).val):=funext inC
    rw [e];exact F.continuous.comp (continuous_subtype_val.comp i.symm.continuous)
  have extQ:ContinuousOn Q U:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have e:U.domRestrict Q=(fun z:U=>(i ⟨F.symm z.val,z.property⟩).val):=funext inU
    rw [e];exact continuous_subtype_val.comp (i.continuous.comp ((F.symm.continuous.comp continuous_subtype_val).subtype_mk _))
  let T:OpenPartialHomeomorph X Z:={
    toPartialEquiv:={
      toFun:=R,invFun:=Q,source:=C,target:=U,
      map_source':=fun q h=>by
        change F.symm (R q)∈B
        rw [show R q=F (i.symm ⟨q,h⟩).val from inC ⟨q,h⟩,F.symm_apply_apply];exact (i.symm ⟨q,h⟩).property,
      map_target':=fun z h=>(inU ⟨z,h⟩).symm ▸ (i ⟨F.symm z,h⟩).property,
      left_inv':=fun q h=>inv ⟨q,h⟩,
      right_inv':=fun z h=>by
        let a:B:=⟨F.symm z,h⟩
        rw [show Q z=(i a).val from inU ⟨z,h⟩,inC,i.symm_apply_apply];exact F.apply_symm_apply z},
    open_source:=co,open_target:=uo,continuousOn_toFun:=extR,continuousOn_invFun:=extQ}
  refine ⟨T,rfl,eq,x.property,?_,inC,?_⟩
  · intro y;rw [show T (i y).val=F (i.symm (i y)).val from inC (i y),i.symm_apply_apply]
  · intro y
    have h:=inv (i y)
    rw [inC,i.symm_apply_apply] at h
    exact h
end
end EMClassification
#print axioms EMClassification.the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane
