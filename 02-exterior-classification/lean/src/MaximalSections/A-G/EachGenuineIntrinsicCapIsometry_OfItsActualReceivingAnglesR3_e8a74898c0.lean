import C30RTod5TheOneSignedOriginalAngularActionWritesItsTrueTimeColumnInAnyOneActualFixedCapAngleR3
import C30RTod5TheExactOriginalInnerCapPairIsTheSameNativeFourMatrixWithItsTrueRadialAndTwoMovingAngularSlotsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- Intrinsic action and metric from the same cap. No statement about
angular coordinates or Jacobian signs is built into this receipt. -/
def C30RTod5CapActionPreservesItsLiteralShape
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(P:StationaryFlow C):Prop :=
  (∀s y,X.Γ (P.eval s y)=X.Γ y) ∧
  ∀s y u v,X.γ (P.eval s y) (mfderiv I₂ I₂ (P.eval s) y u) (mfderiv I₂ I₂ (P.eval s) y v)=X.γ y u v

theorem c30rTod5_a_true_cap_isometry_gives_its_lapse_and_densitized_flux_laws_in_the_identical_angular_reception
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P:StationaryFlow C)(a:ℝ)
    (PS:ContMDiff (RModel.prod I₂) I₂ ∞ (fun p:ℝ×C=>P.eval p.1 p.2))
    (keep:C30RTod5CapActionPreservesItsLiteralShape X P)
    (e:OpenPartialHomeomorph C Ω)
    (es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (z:Ω)(zt:z∈e.target):
    let Γ:=X.Γ∘e.symm
    let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ e
    let V(y:Ω):Ω:=mfderiv I₂ I₂ e (e.symm y)
      (a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t (e.symm y)) 0 (1:ℝ))
    0<Γ z ∧ 0<(c30rTod5WrittenSymmetricPlaneGram γ z).det ∧
    DifferentiableAt ℝ Γ z ∧
    DifferentiableAt ℝ (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det) z ∧
    DifferentiableAt ℝ V z ∧ fderiv ℝ Γ z (V z)=0 ∧
    c30rTod5ActualPlaneVectorDivergence
      (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det • V y) z=0:=by
  classical
  intro Γ γ V
  let y:=e.symm z
  have ys:y∈e.source:=e.map_target zt
  let F(w:ℝ×Ω):Ω:=e (P.eval (a*w.1) (e.symm w.2))
  let U:Set (ℝ×Ω):=univ×ˢe.target
  let p(w:ℝ×Ω):C:=P.eval (a*w.1) (e.symm w.2)
  have Uo:IsOpen U:=isOpen_univ.prod e.open_target
  have jt:ContMDiffOn (RModel.prod I₂) RModel ∞ (fun w:ℝ×Ω=>a*w.1) U:=
    (contMDiff_const.mul contMDiff_fst).contMDiffOn
  have jr:ContMDiffOn (RModel.prod I₂) I₂ ∞ (fun w:ℝ×Ω=>e.symm w.2) U:=
    ei.comp contMDiff_snd.contMDiffOn (fun _ h=>h.2)
  have pm:ContMDiffOn (RModel.prod I₂) I₂ ∞ p U:=PS.comp_contMDiffOn (jt.prodMk jr)
  let O:=U∩p⁻¹' e.source
  have Oo:IsOpen O:=pm.continuousOn.isOpen_inter_preimage Uo e.open_source
  have fm:ContMDiffOn (RModel.prod I₂) I₂ ∞ F O:=
    es.comp (pm.mono inter_subset_left) (fun _ h=>h.2)
  have fc:ContDiffOn ℝ ∞ F O:=by
    apply contMDiffOn_iff_contDiffOn.mp
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at fm
    exact fm
  have oz:(0,z)∈O:=by
    refine ⟨⟨mem_univ _,zt⟩,?_⟩
    change P.eval (a*0) (e.symm z)∈e.source
    simpa only [mul_zero,P.zero] using ys
  have fp:ContDiffAt ℝ 2 F (0,z):=(fc.contDiffAt (Oo.mem_nhds oz)).of_le (by simp)
  have at₀:(fun q:Ω=>F (0,q))=ᶠ[𝓝 z] id:=by
    filter_upwards [e.open_target.eventually_mem zt] with q qt
    simp only [F,mul_zero,P.zero,e.right_inv qt,id_eq]
  obtain ⟨ΓS,γS,_,_⟩:=X.smooth e es ei
  have ΓD:DifferentiableAt ℝ Γ z:=(ΓS.contDiffAt (e.open_target.mem_nhds zt)).differentiableAt (by simp)
  have γD:DifferentiableAt ℝ γ z:=(γS.contDiffAt (e.open_target.mem_nhds zt)).differentiableAt (by simp)
  have rgt:(e∘e.symm)=ᶠ[𝓝 z] id:=
    (e.open_target.eventually_mem zt).mono (fun v vt=>e.right_inv vt)
  have eD:MDifferentiableAt I₂ I₂ e y:=
    (es.contMDiffAt (e.open_source.mem_nhds ys)).mdifferentiableAt (by simp)
  have iD:MDifferentiableAt I₂ I₂ e.symm z:=
    (ei.contMDiffAt (e.open_target.mem_nhds zt)).mdifferentiableAt (by simp)
  have col(v:Ω):mfderiv I₂ I₂ e y (mfderiv I₂ I₂ e.symm z v)=v:=by
    have r:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂) z eD iD v
    change mfderiv I₂ I₂ ((e: C→Ω)∘(e.symm:Ω→C)) z v=
      mfderiv I₂ I₂ e y (mfderiv I₂ I₂ e.symm z v) at r
    rw [rgt.mfderiv_eq (I:=I₂) (I':=I₂),mfderiv_id] at r
    exact r.symm
  have sym(v w:Ω):γ z v w=γ z w v:=
    (X.positive y).2.1 _ _
  have pos(v:Ω)(vn:v≠0):0<γ z v v:=by
    apply (X.positive y).2.2
    intro zero
    let J:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e y
    have Zr: (mfderiv I₂ I₂ e.symm z v : Ω)=0:=zero
    have ee:J (mfderiv I₂ I₂ e.symm z v)=J 0:=congrArg J Zr
    exact vn ((col v).symm.trans (ee.trans J.map_zero))
  have detp:0<(c30rTod5WrittenSymmetricPlaneGram γ z).det:=by
    exact c30rTod5_the_true_positive_angular_bilinear_form_pays_its_own_two_axis_determinant (γ z) sym pos
  have δD:DifferentiableAt ℝ (fun w=>(c30rTod5WrittenSymmetricPlaneGram γ w).det) z:=by
    have D(v w:Ω):DifferentiableAt ℝ (fun q=>γ q v w) z:=
      (γD.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
    apply DifferentiableAt.congr_of_eventuallyEq
      (((D (1,0) (1,0)).mul (D (0,1) (0,1))).sub ((D (1,0) (0,1)).mul (D (1,0) (0,1))))
    exact Eventually.of_forall (fun q=>by simp [c30rTod5WrittenSymmetricPlaneGram,Matrix.det_fin_two])
  have ΔD:DifferentiableAt ℝ (fun w=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ w).det) z:=
    δD.sqrt detp.ne'
  have onT:∀ᶠ t:ℝ in 𝓝 0,(t,z)∈O:=
    ((continuous_id.prodMk continuous_const).continuousAt (x:=(0:ℝ))).preimage_mem_nhds (Oo.mem_nhds oz)
  have keepZ:∀ᶠ t:ℝ in 𝓝 0,Γ (F (t,z))=Γ z:=by
    filter_upwards [onT] with t ht
    change X.Γ (e.symm (e (p (t,z))))=X.Γ y
    rw [e.left_inv ht.2]
    exact keep.1 (a*t) y
  have keepG(v w:Ω):∀ᶠ t:ℝ in 𝓝 0,
      γ (F (t,z)) (fderiv ℝ F (t,z) (0,v)) (fderiv ℝ F (t,z) (0,w))=γ z v w:=by
    filter_upwards [onT] with t ht
    let J(x:Ω):ℝ×Ω:=(t,x)
    let Q:=P.eval (a*t)
    have Vt:p (t,z)∈e.source:=ht.2
    have tz:F (t,z)∈e.target:=e.map_source Vt
    have qS:ContMDiff I₂ I₂ ∞ Q:=
      PS.comp (contMDiff_const.prodMk contMDiff_id)
    have qt:ContMDiffAt I₂ I₂ ∞ (Q∘e.symm) z:=
      qS.contMDiffAt.comp z (ei.contMDiffAt (e.open_target.mem_nhds zt))
    have L:ContDiffAt ℝ ∞ F (t,z):=fc.contDiffAt (Oo.mem_nhds ht)
    have Jd:HasFDerivAt J ((0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)) z:=
      (hasFDerivAt_const (c:=t) z).prodMk ((ContinuousLinearMap.id ℝ Ω).hasFDerivAt)
    have inv:(e.symm∘(F∘J))=ᶠ[𝓝 z]Q∘e.symm:=by
      filter_upwards [qt.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds Vt)] with f h
      exact e.left_inv h
    have out(u:Ω):mfderiv I₂ I₂ e.symm (F (t,z)) (fderiv ℝ F (t,z) (0,u))=
      mfderiv I₂ I₂ Q y (mfderiv I₂ I₂ e.symm z u):=by
      have fd:=((L.differentiableAt (by simp)).hasFDerivAt.comp z Jd)
      have gd:MDifferentiableAt I₂ I₂ (F∘J) z:=fd.differentiableAt.mdifferentiableAt
      have first:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂)
        z ((ei.contMDiffAt (e.open_target.mem_nhds tz)).mdifferentiableAt (by simp)) gd u
      rw [inv.mfderiv_eq (I:=I₂) (I':=I₂),mfderiv_eq_fderiv,fd.fderiv] at first
      have ep:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂)
        z (qS.mdifferentiableAt (by simp)) iD u
      exact first.symm.trans ep
    change X.γ (e.symm (F (t,z))) _ _=X.γ y _ _
    have R:e.symm (F (t,z))=Q y:=e.left_inv Vt
    let f:Ω→Ω→ℝ:=fun a b=>X.γ (Q y) a b
    have r₀:=congrArg (fun x:C=>X.γ x
      (mfderiv I₂ I₂ e.symm (F (t,z)) (fderiv ℝ F (t,z) (0,v)))
      (mfderiv I₂ I₂ e.symm (F (t,z)) (fderiv ℝ F (t,z) (0,w)))) R
    exact r₀.trans ((congrArg₂ f (out v) (out w)).trans (keep.2 (a*t) y _ _))
  let V₀:=c30rTod5NativeWrittenAngularVelocity F
  obtain ⟨vd,gz,dv⟩:=
    c30rTod5_the_original_joint_angular_motion_gives_its_own_lapse_constancy_and_true_densitized_divergence
      F γ Γ z fp γD ΓD at₀ sym detp keepG keepZ
  let Z:C30RTod5FixedNativePhysicalTerminalCapAngles C:={
    X with
    Y:=fun x=>a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t x) 0 (1:ℝ)
    smooth:=fun d ds di=>by
      obtain ⟨L,G,_,W⟩:=X.smooth d ds di
      refine ⟨L,G,?_,W⟩
      have Q:=c30rTod5_the_original_stationary_angular_generator_has_a_smooth_written_value_in_each_actual_cap_chart
        (fun t x=>P.eval t x) P.zero PS d ds di
      have eq:(fun z=> (mfderiv I₂ I₂ d (d.symm z):Ω→L[ℝ]Ω)
          (a • (mfderiv RModel I₂ (fun t:ℝ=>P.eval t (d.symm z)) 0 (1:ℝ):Ω)))=
          (fun z=>a • (mfderiv I₂ I₂ d (d.symm z):Ω→L[ℝ]Ω)
            (mfderiv RModel I₂ (fun t:ℝ=>P.eval t (d.symm z)) 0 (1:ℝ))) :=by
        funext z
        exact (mfderiv I₂ I₂ d (d.symm z):Ω→L[ℝ]Ω).map_smul a _
      exact eq.symm ▸ ((contDiffOn_const (c:=a)).smul Q) }
  have vr:V₀=ᶠ[𝓝 z] V:=by
    filter_upwards [e.open_target.eventually_mem zt] with v vt
    exact (c30rTod5_the_actual_original_signed_angle_action_pays_its_exact_physical_time_leg_in_its_own_receiving_chart
      Z P a PS (fun _=>rfl) e es ei v vt).2
  refine ⟨(X.positive y).1,detp,ΓD,ΔD,vd.congr_of_eventuallyEq vr.symm,?_,?_⟩
  · rw [←vr.eq_of_nhds]
    exact gz
  · unfold c30rTod5ActualPlaneVectorDivergence at dv ⊢
    have h:(fun w=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ w).det • V₀ w)=ᶠ[𝓝 z]
        (fun w=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ w).det • V w):=
      vr.mono (fun w hw=>congrArg (fun v:Ω=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ w).det • v) hw)
    rw [←h.fderiv_eq]
    exact dv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_cap_isometry_gives_its_lapse_and_densitized_flux_laws_in_the_identical_angular_reception
