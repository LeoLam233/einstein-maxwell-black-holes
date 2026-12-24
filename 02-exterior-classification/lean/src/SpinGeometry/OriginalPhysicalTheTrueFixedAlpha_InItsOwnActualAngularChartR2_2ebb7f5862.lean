import C30RSeatSpin.OriginalPhysicalTheActualFixedAlphaAmbientTurnHasItsTrueSmoothInverseAndWritesTheSameFinalGraphGermR2
import C30RSeatSpin.OriginalPhysicalThePrescribedMovingAlphaAnnulusPaysItsOwnUniformFinalFluxAndCurvatureRowsR2
import Mathlib.Topology.Compactness.LocallyCompact

/-! The analytic compact buffers required by the actual final extreme
graph are consequences of the original angular overlap and the same
positive radial ratios. The physical negative-time recut is used on a
compact neighborhood of its unchanged zero-time section. Thus both the
whole final slab and its original ambient comparison stay in one true
launch chart, including when the moving height is inserted later. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

variable {C : Type*} [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

set_option maxHeartbeats 2200000 in
theorem the_actual_fixed_alpha_unit_slab_creates_its_own_nested_compact_spatial_and_ambient_buffers_in_one_true_physical_angular_room
    (i : C) (Φ : C×ℝ→C)
    (sm : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀y,Φ (y,0)=y) (grp : ∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (K Kplus : Set Y) (Kc : IsCompact K) (Kp : IsCompact Kplus)
    (angular : K⊆interior Kplus) (own : Kplus⊆(chartAt Y i).target) :
    let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
    let U₀ := originalCylinderAxisCL ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
    let S₀ := originalNativeAllTimeRadiusAngle ⁻¹' (Icc (Real.exp (-1)/2) 2×ˢKplus)
    let Uβ := originalNativeAllTimeRadiusAngle ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
    let Z₀ := actualGraphTiltedRepackImmersion (fun _=>0)
    let f := actualFixedAlphaOriginalNativeTurn i Φ (-1)
    let O := actualOriginalFixedAlphaPhaseEquiv.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ (-1)
    ∃K₃ : Set W,∃B₄ : Set E,
      IsCompact K₃ ∧ W₀⊆interior K₃ ∧ K₃⊆U₀ ∧ IsCompact B₄ ∧ MapsTo Z₀ K₃ (interior B₄) ∧
      B₄⊆O ∧ MapsTo f B₄ Uβ ∧ IsCompact (f '' B₄) ∧ f '' B₄⊆S₀ := by
  intro W₀ U₀ S₀ Uβ Z₀ f O
  have eq : (originalCylinderAxisCL.symm : ℝ×Y→W) '' (Icc (Real.exp (-1)) 1×ˢK)=W₀ := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      change originalCylinderAxisCL (originalCylinderAxisCL.symm w)∈Icc (Real.exp (-1)) 1×ˢK
      rwa [originalCylinderAxisCL.apply_symm_apply]
    · intro hx
      exact ⟨originalCylinderAxisCL x,hx,originalCylinderAxisCL.symm_apply_apply x⟩
  have Wc : IsCompact W₀ := eq ▸ ((isCompact_Icc.prod Kc).image originalCylinderAxisCL.symm.continuous)
  have Uo : IsOpen U₀ := (isOpen_Ioo.prod isOpen_interior).preimage originalCylinderAxisCL.continuous
  have Wu : W₀⊆U₀ := by
    intro x hx
    have e : 0<Real.exp (-1) := Real.exp_pos _
    exact ⟨⟨(show Real.exp (-1)/2<Real.exp (-1) by linarith only [e]).trans_le hx.1.1,
      hx.1.2.trans_lt (by norm_num)⟩,angular hx.2⟩
  obtain ⟨L,Lc,Wl,Lu⟩ := exists_compact_between Wc Uo Wu
  have Zc : Continuous Z₀ :=
    actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨Oo,_,fs,_,_,_,_,_,atZero⟩ :=
    the_original_fixed_alpha_room_has_two_actual_smooth_directions_which_move_only_its_own_physical_angle i Φ (-1) sm zero grp
  obtain ⟨_,_,Vo,sub,_⟩ :=
    the_same_fixed_alpha_unit_slab_has_its_true_open_buffer_and_compact_physical_radius_angle_thresholds K Kplus Kp angular
  let Q₀ : Set E := O ∩ f ⁻¹' Uβ
  have Qo : IsOpen Q₀ := fs.continuousOn.isOpen_inter_preimage Oo Vo
  have chart (x : W) (hx : x∈L) : actualEndFixedAlphaDirection x∈(chartAt Y i).target :=
    own (interior_subset (Lu hx).2)
  have EqPhase (x : W) :
      Z₀ x=actualOriginalFixedAlphaPhaseEquiv (0,actualEndFixedAlphaRadius x,actualEndFixedAlphaDirection x) := by
    apply actualOriginalFixedAlphaPhaseEquiv.symm.injective
    rw [actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply]
    rfl
  have radii (x : W) :
      originalNativeAllTimeRadiusAngle (Z₀ x)=originalCylinderAxisCL x := by
    rw [EqPhase x]
    exact congrArg Prod.snd (actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply (0,originalCylinderAxisCL x))
  have maps : MapsTo Z₀ L Q₀ := by
    intro x hx
    obtain ⟨zo,_,same,_⟩ := atZero (actualEndFixedAlphaRadius x) (actualEndFixedAlphaDirection x) (chart x hx)
    have Ux : Z₀ x∈Uβ := by
      change originalNativeAllTimeRadiusAngle (Z₀ x)∈Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus
      rw [radii x]
      exact Lu hx
    rw [←EqPhase x] at zo same
    change f (Z₀ x)=Z₀ x at same
    change Z₀ x∈O ∧ f (Z₀ x)∈Uβ
    rw [same]
    exact ⟨zo,Ux⟩
  obtain ⟨B,Bc,Lb,Bq⟩ := exists_compact_between (Lc.image Zc) Qo (MapsTo.image_subset maps)
  have BO : B⊆O := fun _ h=>(Bq h).1
  have BU : MapsTo f B Uβ := fun _ h=>(Bq h).2
  exact ⟨L,B,Lc,Wl,Lu,Bc,fun x hx=>Lb ⟨x,hx,rfl⟩,BO,BU,
    Bc.image_of_continuousOn (fs.continuousOn.mono BO),MapsTo.image_subset (fun _ h=>sub (BU h))⟩

#print axioms the_actual_fixed_alpha_unit_slab_creates_its_own_nested_compact_spatial_and_ambient_buffers_in_one_true_physical_angular_room
end
end EMClassification.Tod3.C30RSeatFlux
