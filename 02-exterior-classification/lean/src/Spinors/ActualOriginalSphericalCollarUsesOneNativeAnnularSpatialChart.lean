import integration_tod3.SpinActualSphericalProductSignCover
import integration_tod3.SpinActualRestrictedPhysicalLift
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! Use the whole genuine cylinder around each compact spherical cut
as ONE spatial chart. No stereographic seam cuts a boundary cycle.
Its physical height t and angular direction ω have the actual
Cartesian label (t-lower)ω and fill the punctured three-space. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Metric SpinClifford Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

def actualSpinStrictEndHeightRadius (b:ℝ) : (Ioi b)≃ₜIoi (0:ℝ) where
  toFun t:=⟨t.val-b,by change 0<t.val-b;exact sub_pos.mpr t.property⟩
  invFun r:=⟨r.val+b,by have h:0<r.val:=r.property;change b<r.val+b;linarith⟩
  left_inv t:=Subtype.ext (sub_add_cancel _ _)
  right_inv r:=Subtype.ext (add_sub_cancel_right _ _)
  continuous_toFun:=((continuous_subtype_val.sub continuous_const).subtype_mk _)
  continuous_invFun:=((continuous_subtype_val.add continuous_const).subtype_mk _)

def actualSpinSphericalPolarAnnulus (b:ℝ) : (ActualEndUnitSphere×Ioi b)≃ₜ({0}ᶜ:Set SpaceModel) :=
  ((Homeomorph.refl ActualEndUnitSphere).prodCongr (actualSpinStrictEndHeightRadius b)).trans (homeomorphUnitSphereProd SpaceModel).symm

theorem actual_spin_polar_collar_uses_the_physical_angular_and_height_values (b:ℝ) (v:ActualEndUnitSphere×Ioi b) :
    (actualSpinSphericalPolarAnnulus b v).val=(v.2.val-b) • v.1.val := rfl

theorem actual_spin_entire_original_end_collar_is_one_real_spatial_atlas_window
    {M:Type*} [TopologicalSpace M] (C:ActualTopologicalProductCollar M ActualEndUnitSphere) (w:C.U) :
    ∃e:OpenPartialHomeomorph M SpaceModel,e.source=(C.U:Set M) ∧ e.target=({0}ᶜ:Set SpaceModel) ∧
      ∀x:C.U,e x.val=((C.coordinates x).2.val-C.lower) • (C.coordinates x).1.val := by
  let _ : Nonempty C.U:=⟨w⟩
  let O:Set SpaceModel:={0}ᶜ
  let H:=C.coordinates.trans (actualSpinSphericalPolarAnnulus C.lower)
  let g:C.U→SpaceModel:=fun x=>(H x).val
  have op:IsOpen O:=isOpen_compl_singleton
  have em:Topology.IsOpenEmbedding g:=op.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  let e₀:=em.toOpenPartialHomeomorph g
  let I:=ActualSpatialMetricAtlas.restrictOpenInclusion (C.U:Set M) C.U.isOpen
  have top:e₀.source=univ:=em.toOpenPartialHomeomorph_source _
  have src:I.source=univ:=C.U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have tar:I.target=(C.U:Set M):=ActualSpatialMetricAtlas.restrictOpenInclusion_target _ _
  have into:e₀.target=O:=by
    rw [show e₀.target=range g from em.toOpenPartialHomeomorph_target _]
    ext y;constructor
    · rintro ⟨x,rfl⟩;exact (H x).property
    · intro h;exact ⟨H.symm ⟨y,h⟩,congrArg Subtype.val (H.apply_symm_apply ⟨y,h⟩)⟩
  refine ⟨I.symm.trans e₀,?_,?_,?_⟩
  · change I.target∩ I.symm ⁻¹' e₀.source=(C.U:Set M)
    rw [tar,top,preimage_univ,inter_univ]
  · change e₀.target∩e₀.symm ⁻¹' I.source=O
    rw [into,src,preimage_univ,inter_univ]
  · intro x
    have xr:I.symm x.val=x:=by
      rw [←show I x=x.val from ActualSpatialMetricAtlas.restrictOpenInclusion_apply _ _ x]
      exact I.left_inv (src.symm ▸ mem_univ x)
    change e₀ (I.symm x.val)=_
    rw [xr,show e₀ x=g x from congrFun (em.toOpenPartialHomeomorph_apply g) x]
    exact actual_spin_polar_collar_uses_the_physical_angular_and_height_values C.lower (C.coordinates x)

#print axioms actual_spin_polar_collar_uses_the_physical_angular_and_height_values
#print axioms actual_spin_entire_original_end_collar_is_one_real_spatial_atlas_window
end
end EMClassification.Tod3.SpinObstruction