import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4

/-! The same Kerr--Newman BL radius shifted by M, and the complete
native angular sphere, give the genuine original Cartesian domain. -/
namespace EMClassification.KNConverse
open Set Function Metric Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

def knActualShiftedCartesianOpen (P:Parameters) : Opens SpaceModel :=
  ⟨{x|outer P-P.M<‖x‖},isOpen_lt continuous_const continuous_norm⟩

def knActualShiftedCartesianRadialSphereHomeomorph (P:Parameters) :
    (Ioi (outer P)×KNUnitDirection)≃ₜknActualShiftedCartesianOpen P := by
  let D:=knActualShiftedCartesianOpen P
  let N:=knActualNativeSphereHomeomorph
  have G : P.M≤outer P:=(kn_original_root_exact_and_nonnegative P (outer P)).2.2
  let b:=outer P-P.M
  have B : 0≤b:=sub_nonneg.mpr G
  have P0 (p:Ioi (outer P)×KNUnitDirection):0<p.1.val-P.M :=
    sub_pos.mpr (G.trans_lt p.1.property)
  have U (n:KNUnitDirection):‖(N n).val‖=1:=by
    have s:dist (N n).val 0=1:=(N n).property
    simpa only [dist_zero_right] using s
  have q0 (x:D):0<‖x.val‖:=B.trans_lt x.property
  let F:=fun p:Ioi (outer P)×KNUnitDirection=>
    (p.1.val-P.M) • (N p.2).val
  have Fnorm (p:Ioi (outer P)×KNUnitDirection):‖F p‖=p.1.val-P.M:=by
    rw [show F p=(p.1.val-P.M) • (N p.2).val from rfl,norm_smul,
      Real.norm_eq_abs,abs_of_pos (P0 p),U p.2,mul_one]
  let f:=fun p:Ioi (outer P)×KNUnitDirection=>(⟨F p,by
    change b<‖F p‖
    rw [Fnorm]
    exact sub_lt_sub_right p.1.property _⟩:D)
  let d:=fun x:D=>(⟨‖x.val‖⁻¹ • x.val,by
    change dist (‖x.val‖⁻¹ • x.val) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q0 x)),
      inv_mul_cancel₀ (q0 x).ne']⟩:sphere (0:SpaceModel) 1)
  let g:=fun x:D=>
    ((⟨‖x.val‖+P.M,by
      have J:b<‖x.val‖:=x.property
      change outer P-P.M<‖x.val‖ at J
      exact sub_lt_iff_lt_add.mp J⟩:Ioi (outer P)),N.symm (d x))
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro p
    apply Prod.ext
    · apply Subtype.ext
      change ‖F p‖+P.M=p.1.val
      rw [Fnorm,sub_add_cancel]
    · change N.symm (d (f p))=p.2
      apply N.injective
      rw [N.apply_symm_apply]
      apply Subtype.ext
      change ‖F p‖⁻¹ • F p=(N p.2).val
      rw [Fnorm]
      change (p.1.val-P.M)⁻¹ • ((p.1.val-P.M) • (N p.2).val)=_
      rw [smul_smul,inv_mul_cancel₀ (P0 p).ne',one_smul]
  · intro x
    apply Subtype.ext
    change (‖x.val‖+P.M-P.M) • (N (N.symm (d x))).val=x.val
    rw [N.apply_symm_apply,add_sub_cancel_right]
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val)=x.val
    rw [smul_smul,mul_inv_cancel₀ (q0 x).ne',one_smul]
  · apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_fst).sub continuous_const).smul
      (continuous_subtype_val.comp (N.continuous.comp continuous_snd))
  · apply Continuous.prodMk
    · exact ((continuous_norm.comp continuous_subtype_val).add continuous_const).subtype_mk _
    · apply N.symm.continuous.comp
      apply Continuous.subtype_mk
      exact ((continuous_norm.comp continuous_subtype_val).inv₀ (fun x=>(q0 x).ne')).smul continuous_subtype_val

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualShiftedCartesianRadialSphereHomeomorph
