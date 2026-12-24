import integration_tod3.RecoveryActualPuncturedHomeomorphism
import Mathlib.Topology.Homotopy.Basic

/-! In the original selected end, composing the developing map with its
own asymptotic orthogonal inverse fixes the sphere marking. The actual
linear homotopy avoids every labeled center, and the normalized direction
about EACH center is homotopic to the identity of the original sphere. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev C30RDevelopedSphere := sphere (0 : SpaceModel) 1

theorem actual_developed_sphere_norm (p : C30RDevelopedSphere) : ‖p.val‖=1 := by
  have H := p.property
  rwa [mem_sphere,dist_zero_right] at H

def actualDevelopedSphereNormalize (v : SpaceModel) (hv : v≠0) : C30RDevelopedSphere :=
  ⟨‖v‖⁻¹ • v,by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

def actualRecoveryLargeSpherePoint (r : ℝ) (θ : C30RDevelopedSphere) : SpaceModel := r • θ.val

theorem actual_recovery_normalized_outer_sphere_radius (r : ℝ) (r0 : 0<r) (θ : C30RDevelopedSphere) :
    ‖actualRecoveryLargeSpherePoint r θ‖=r := by
  rw [actualRecoveryLargeSpherePoint,norm_smul,Real.norm_of_nonneg r0.le,actual_developed_sphere_norm,mul_one]

theorem actual_recovery_original_outer_sphere_chord_never_hits_centers
    {I : Type*} (p : I→SpaceModel) (r M : ℝ) (r0 : 0<r) (_m0 : 0≤M)
    (Y : C30RDevelopedSphere→SpaceModel) (near : ∀ θ,‖Y θ-actualRecoveryLargeSpherePoint r θ‖≤M)
    (far : ∀ i,M+‖p i‖<r) (t : unitInterval) (θ : C30RDevelopedSphere) :
    actualRecoveryLargeSpherePoint r θ+(t:ℝ) • (Y θ-actualRecoveryLargeSpherePoint r θ)∉range p := by
  let s := actualRecoveryLargeSpherePoint r θ
  let v := (t:ℝ) • (Y θ-s)
  have small : ‖v‖≤M := by
    change ‖(t:ℝ) • (Y θ-s)‖≤M
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_mul t.property.2 (near θ) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  rintro ⟨i,eq⟩
  change p i=s+v at eq
  have tri := norm_sub_le (p i) v
  have normS := actual_recovery_normalized_outer_sphere_radius r r0 θ
  change ‖s‖=r at normS
  rw [eq,add_sub_cancel_right,normS,←eq] at tri
  linarith only [tri,small,far i]

theorem actual_recovery_original_large_spheres_same_class_off_ALL_centers
    {I : Type*} (p : I→SpaceModel) (r M : ℝ) (r0 : 0<r) (m0 : 0≤M)
    (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (Y : C30RDevelopedSphere→SpaceModel) (Ys : Continuous Y)
    (near : ∀ θ,‖Y θ-A (actualRecoveryLargeSpherePoint r θ)‖≤M) (far : ∀ i,M+‖p i‖<r) :
    ∃ f g : C(C30RDevelopedSphere,EndAvoid p),f.Homotopic g ∧
      (∀ θ,(f θ).val=actualRecoveryLargeSpherePoint r θ) ∧ (∀ θ,(g θ).val=A.symm (Y θ)) := by
  let s := actualRecoveryLargeSpherePoint r
  let W := fun θ=>A.symm (Y θ)
  have err (θ) : ‖W θ-s θ‖≤M := by
    have E : W θ-s θ=A.symm (Y θ-A (s θ)) := by rw [map_sub,A.symm_apply_apply]
    rw [E,A.symm.norm_map]
    exact near θ
  let h := fun z : unitInterval×C30RDevelopedSphere=>s z.2+(z.1:ℝ) • (W z.2-s z.2)
  have ct := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : unitInterval×C30RDevelopedSphere→unitInterval))
  have sC : Continuous s := (show Continuous (fun _ : C30RDevelopedSphere=>r) from continuous_const).smul continuous_subtype_val
  have wC : Continuous W := A.symm.continuous.comp Ys
  have hc : Continuous h := (sC.comp continuous_snd).add (ct.smul ((wC.sub sC).comp continuous_snd))
  let H : C(unitInterval×C30RDevelopedSphere,EndAvoid p) :=
    ⟨fun z=>⟨h z,actual_recovery_original_outer_sphere_chord_never_hits_centers p r M r0 m0 W err far z.1 z.2⟩,
      hc.subtype_mk _⟩
  let f : C(C30RDevelopedSphere,EndAvoid p) := ⟨fun θ=>H (0,θ),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(C30RDevelopedSphere,EndAvoid p) := ⟨fun θ=>H (1,θ),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f,g,⟨{ toContinuousMap := H, map_zero_left := fun _=>rfl, map_one_left := fun _=>rfl }⟩,?_,?_⟩
  · intro θ
    change s θ+((0:unitInterval):ℝ) • (W θ-s θ)=s θ
    simp
  · intro θ
    change s θ+((1:unitInterval):ℝ) • (W θ-s θ)=W θ
    simp

theorem actual_recovery_original_end_direction_has_identity_sphere_class
    (a : SpaceModel) (r M : ℝ) (r0 : 0<r) (m0 : 0≤M)
    (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (Y : C30RDevelopedSphere→SpaceModel) (Ys : Continuous Y)
    (near : ∀ θ,‖Y θ-A (actualRecoveryLargeSpherePoint r θ)‖≤M) (far : M+‖a‖<r) :
    ∃ g : C(C30RDevelopedSphere,C30RDevelopedSphere),(ContinuousMap.id C30RDevelopedSphere).Homotopic g ∧
      ∀ θ,(g θ).val=‖A.symm (Y θ)-a‖⁻¹ • (A.symm (Y θ)-a) := by
  let s := actualRecoveryLargeSpherePoint r
  let W := fun θ=>A.symm (Y θ)-a
  have err (θ) : ‖W θ-s θ‖≤M+‖a‖ := by
    have E : W θ-s θ=A.symm (Y θ-A (s θ))-a := by rw [map_sub,A.symm_apply_apply]; unfold W; abel
    rw [E]
    exact (norm_sub_le _ _).trans (by rw [A.symm.norm_map]; exact add_le_add (near θ) (le_refl ‖a‖))
  let h := fun z : unitInterval×C30RDevelopedSphere=>s z.2+(z.1:ℝ) • (W z.2-s z.2)
  have ht (z : unitInterval×C30RDevelopedSphere) : h z≠0 := by
    have N := actual_recovery_original_outer_sphere_chord_never_hits_centers (fun _ : Unit=>(0:SpaceModel))
      r (M+‖a‖) r0 (add_nonneg m0 (norm_nonneg _)) W err (fun _=>by simpa using far) z.1 z.2
    exact fun e=>N ⟨(),e.symm⟩
  have ct := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : unitInterval×C30RDevelopedSphere→unitInterval))
  have sC : Continuous s := (show Continuous (fun _ : C30RDevelopedSphere=>r) from continuous_const).smul continuous_subtype_val
  have wC : Continuous W := (A.symm.continuous.comp Ys).sub continuous_const
  have hc : Continuous h := (sC.comp continuous_snd).add (ct.smul ((wC.sub sC).comp continuous_snd))
  let H : C(unitInterval×C30RDevelopedSphere,C30RDevelopedSphere) :=
    ⟨fun z=>actualDevelopedSphereNormalize (h z) (ht z),
      (((hc.norm.inv₀ (fun z=>norm_ne_zero_iff.mpr (ht z))).smul hc).subtype_mk _)⟩
  let g : C(C30RDevelopedSphere,C30RDevelopedSphere) := ⟨fun θ=>H (1,θ),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := fun _=>rfl }⟩,?_⟩
  · intro θ
    apply Subtype.ext
    change ‖h (0,θ)‖⁻¹ • h (0,θ)=θ.val
    have h0 : h (0,θ)=s θ := by simp [h]
    rw [h0,actual_recovery_normalized_outer_sphere_radius r r0 θ]
    change r⁻¹ • (r • θ.val)=θ.val
    rw [smul_smul,inv_mul_cancel₀ r0.ne',one_smul]
  · intro θ
    have h1 : h (1,θ)=W θ := by simp [h]
    change ‖h (1,θ)‖⁻¹ • h (1,θ)=‖W θ‖⁻¹ • W θ
    rw [h1]

#print axioms actual_recovery_original_outer_sphere_chord_never_hits_centers
#print axioms actual_recovery_original_large_spheres_same_class_off_ALL_centers
#print axioms actual_recovery_original_end_direction_has_identity_sphere_class
end
end EMClassification.Tod3.Recovery
