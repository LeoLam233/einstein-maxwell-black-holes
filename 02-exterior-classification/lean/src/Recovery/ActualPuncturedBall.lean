import integration_tod3.RecoveryActualPuncturedHomeomorphism
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! The local punctured balls of C30R L5301–5311 are connected
as actual subsets of the same Euclidean development. Pulling one
back through the proved restricted homeomorphism keeps connectedness
in the original section, not in an artificial parameter space. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Topology
open scoped Topology
noncomputable section

abbrev actualPuncturedBall (a : SpaceModel) (R : ℝ) : Set SpaceModel :=
  ball a R \ {a}

theorem actual_punctured_ball_pathconnected (a : SpaceModel) (R : ℝ) (R0 : 0<R) :
    IsPathConnected (actualPuncturedBall a R) := by
  let B := Homeomorph.unitBall (E:=SpaceModel)
  let F := fun x : SpaceModel=>a+R • (B x).val
  have cont : Continuous F :=
    (show Continuous (fun _ : SpaceModel=>a) from continuous_const).add
      ((show Continuous (fun _ : SpaceModel=>R) from continuous_const).smul
        (show Continuous (fun x : SpaceModel=>(B x).val) from continuous_subtype_val.comp B.continuous))
  have F0 : F 0=a := by
    change a+R • (B 0).val=a
    rw [Homeomorph.coe_unitBall_apply_zero,smul_zero,add_zero]
  have inB (x : SpaceModel) : ‖(B x).val‖<1 := by
    simpa only [mem_ball,dist_zero_right] using (B x).prop
  have d (x : SpaceModel) : ‖F x-a‖=R*‖(B x).val‖ := by
    change ‖a+R • (B x).val-a‖=R*‖(B x).val‖
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg R0.le]
  have inv (x : SpaceModel) (h : F x=a) : x=0 := by
    have H : a+R • (B x).val=a := h
    have S : R • (B x).val=0 := add_left_cancel (H.trans (add_zero a).symm)
    have E : (B x).val=0 := (smul_eq_zero.mp S).resolve_left R0.ne'
    apply B.injective
    apply Subtype.ext
    rw [E,Homeomorph.coe_unitBall_apply_zero]
  have E : F '' ({0}ᶜ : Set SpaceModel)=actualPuncturedBall a R := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,fun h=>hy (inv y h)⟩
      rw [mem_ball,dist_eq_norm,d]
      nlinarith only [mul_lt_mul_of_pos_left (inB y) R0]
    · intro hx
      have H : ‖x-a‖<R := by simpa only [mem_ball,dist_eq_norm] using hx.1
      let v := R⁻¹ • (x-a)
      have hv : ‖v‖<1 := by
        unfold v
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),inv_mul_eq_div,div_lt_iff₀ R0,one_mul]
        exact H
      let z : ball (0:SpaceModel) 1 := ⟨v,by simpa only [mem_ball,dist_zero_right] using hv⟩
      let y := B.symm z
      have re : F y=x := by
        change a+R • (B (B.symm z)).val=x
        rw [B.apply_symm_apply]
        change a+R • (R⁻¹ • (x-a))=x
        rw [smul_smul,mul_inv_cancel₀ R0.ne',one_smul,add_sub_cancel]
      refine ⟨y,?_ ,re⟩
      intro hz
      have y0 : y=0 := hz
      rw [y0,F0] at re
      exact hx.2 re.symm
  rw [←E]
  exact (isPathConnected_compl_singleton_of_one_lt_rank actual_recovery_cartesian_rank (0:SpaceModel)).image cont

theorem actual_recovery_preimage_of_punctured_ball_is_preconnected
    {M : Type*} [TopologicalSpace M] {ι : Type*}
    (Y : M→SpaceModel) (P : ι→SpaceModel)
    (E : EndRestricted Y P ≃ₜ EndAvoid P)
    (reads : ∀ x,E x=cutDevelopment Y P x)
    (a : SpaceModel) (r : ℝ) (r0 : 0<r)
    (sub : actualPuncturedBall a r⊆EndAvoid P) :
    IsPreconnected (Y ⁻¹' actualPuncturedBall a r) := by
  let U := actualPuncturedBall a r
  let _ : PreconnectedSpace U := Subtype.preconnectedSpace
    (actual_punctured_ball_pathconnected a r r0).isConnected.isPreconnected
  let _I : U→EndAvoid P := fun y=>⟨y.val,sub y.prop⟩
  let k : U→M := fun y=>(E.symm (_I y)).val
  have kc : Continuous k := continuous_subtype_val.comp
    (E.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have G : Set.range k=Y ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have h : Y (k y)=y.val := by
        have w := reads (E.symm (_I y))
        rw [E.apply_symm_apply] at w
        exact (congrArg Subtype.val w).symm
      change Y (k y)∈U
      rw [h]
      exact y.prop
    · intro hx
      let z : EndRestricted Y P := ⟨x,sub hx⟩
      let y : U := ⟨Y x,hx⟩
      refine ⟨y,?_⟩
      have h : _I y=E z := (reads z).symm
      change (E.symm (_I y)).val=x
      rw [h,E.symm_apply_apply]
  rw [←G]
  exact isPreconnected_range kc

#print axioms actual_punctured_ball_pathconnected
#print axioms actual_recovery_preimage_of_punctured_ball_is_preconnected
end
end EMClassification.Tod3.Recovery
