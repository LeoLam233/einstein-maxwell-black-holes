import C30RTod5EachGenuineIntrinsicCapIsometrySuppliesTheSamePhysicalLapseAndDensitizedAngularFluxInAnyOfItsActualReceivingAnglesR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

private theorem originalChartHasItsTruePositiveScreen6
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (e:OpenPartialHomeomorph C Ω)
    (es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (z:Ω)(zt:z∈e.target):
    let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ e
    0<X.Γ (e.symm z) ∧ (∀v w:Ω,γ z v w=γ z w v) ∧ ∀v:Ω,v≠0→0<γ z v v:=by
  intro γ
  let y:=e.symm z
  have ys:y∈e.source:=e.map_target zt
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
  exact ⟨(X.positive y).1,sym,pos⟩

/-- All the intrinsic hypotheses refer to the one original signed action. A single
actual angular reception supplies its true Jacobian, velocity, and three pulled
traces, simultaneously on one working germ, with its original angular grouping. -/
theorem c30rTod6_the_one_actual_intrinsic_end_motion_produces_the_joint_original_chart_germ_its_true_group_velocity_and_all_three_invariant_measured_traces
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P:StationaryFlow C)(a:ℝ)
    (PS:ContMDiff (RModel.prod I₂) I₂ ∞ (fun p:ℝ×C=>P.eval p.1 p.2))
    (keep:C30RTod5CapActionPreservesItsLiteralShape X P)
    (gen:∀y,X.Y y=a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t y) 0 (1:ℝ))
    (trace:C→ℝ×ℝ×ℝ)(fixed:∀t y,trace (P.eval t y)=trace y)
    (e:OpenPartialHomeomorph C Ω)
    (es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (z:Ω)(zt:z∈e.target):
    let Γ:=X.Γ∘e.symm
    let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ e
    let tr:=trace∘e.symm
    let Y₀:=fun q:Ω=>mfderiv I₂ I₂ e (e.symm q) (X.Y (e.symm q))
    let F:=fun w:ℝ×Ω=>e (P.eval (a*w.1) (e.symm w.2))
    ∃r:ℝ,0<r ∧ Metric.ball z r⊆e.target ∧
      ContDiffOn ℝ ∞ F (Ioo (-r) r ×ˢ Metric.ball z r) ∧
      ContDiffOn ℝ ∞ Γ (Metric.ball z r) ∧ ContDiffOn ℝ ∞ γ (Metric.ball z r) ∧
      (∀q∈Metric.ball z r,0<Γ q ∧ (∀v w:Ω,γ q v w=γ q w v) ∧ ∀v:Ω,v≠0→0<γ q v v) ∧
      (∀q∈Metric.ball z r,F (0,q)=q) ∧
      (∀ᶠ t:ℝ in 𝓝 0,(fun u:ℝ=>F (t,F (u,z)))=ᶠ[𝓝 0](fun u=>F (u,F (t,z)))) ∧
      (∀ᶠ t:ℝ in 𝓝 0,(∀v w:Ω,γ (F (t,z)) (fderiv ℝ F (t,z) (0,v)) (fderiv ℝ F (t,z) (0,w))=γ z v w) ∧
                       Γ (F (t,z))=Γ z ∧ tr (F (t,z))=tr z) ∧
      ∀q∈Metric.ball z r,Y₀ q=c30rTod5NativeWrittenAngularVelocity F q:=by
  classical
  intro Γ γ tr Y₀ F
  let y:=e.symm z
  have ys:y∈e.source:=e.map_target zt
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
  have iD:MDifferentiableAt I₂ I₂ e.symm z:=
    (ei.contMDiffAt (e.open_target.mem_nhds zt)).mdifferentiableAt (by simp)
  have onT:∀ᶠ t:ℝ in 𝓝 0,(t,z)∈O:=
    ((continuous_id.prodMk continuous_const).continuousAt (x:=(0:ℝ))).preimage_mem_nhds (Oo.mem_nhds oz)
  have keepZ:∀ᶠ t:ℝ in 𝓝 0,Γ (F (t,z))=Γ z:=by
    filter_upwards [onT] with t ht
    change X.Γ (e.symm (e (p (t,z))))=X.Γ y
    rw [e.left_inv ht.2]
    exact keep.1 (a*t) y
  have keepG:∀ᶠ t:ℝ in 𝓝 0,∀v w:Ω,
      γ (F (t,z)) (fderiv ℝ F (t,z) (0,v)) (fderiv ℝ F (t,z) (0,w))=γ z v w:=by
    filter_upwards [onT] with t ht
    intro v w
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
  obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp Oo (0,z) oz
  have rect:Ioo (-r) r ×ˢ Metric.ball z r⊆O:=by
    rintro ⟨t,q⟩ ⟨tm,qm⟩
    apply sub
    change dist (t,q) ((0:ℝ),z)<r
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨abs_lt.mpr tm,qm⟩
  have center(q:Ω)(hq:q∈Metric.ball z r):(0,q)∈O:=rect ⟨⟨neg_lt_zero.mpr rp,rp⟩,hq⟩
  have inside:Metric.ball z r⊆e.target:=fun q h=>(center q h).1.2
  obtain ⟨ΓS,γS,_,_⟩:=X.smooth e es ei
  have group:∀ᶠ t:ℝ in 𝓝 0,(fun u:ℝ=>F (t,F (u,z)))=ᶠ[𝓝 0](fun u=>F (u,F (t,z))):=by
    filter_upwards [onT] with t ht
    filter_upwards [onT] with u hu
    change e (P.eval (a*t) (e.symm (e (p (u,z)))))=e (P.eval (a*u) (e.symm (e (p (t,z)))))
    rw [e.left_inv hu.2,e.left_inv ht.2]
    change e (P.eval (a*t) (P.eval (a*u) y))=e (P.eval (a*u) (P.eval (a*t) y))
    rw [←P.add,←P.add,add_comm (a*t) (a*u)]
  refine ⟨r,rp,inside,fc.mono rect,ΓS.mono inside,γS.mono inside,
    (fun q h=>originalChartHasItsTruePositiveScreen6 X e es ei q (inside h)),?_,group,?_,?_⟩
  · intro q h
    simp only [F,mul_zero,P.zero,e.right_inv (inside h)]
  · filter_upwards [onT,keepG,keepZ] with t ht gm zm
    refine ⟨gm,zm,?_⟩
    change trace (e.symm (e (p (t,z))))=trace y
    rw [e.left_inv ht.2]
    exact fixed (a*t) y
  · intro q h
    exact (c30rTod5_the_actual_original_signed_angle_action_pays_its_exact_physical_time_leg_in_its_own_receiving_chart
      X P a PS gen e es ei q (inside h)).2.symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_one_actual_intrinsic_end_motion_produces_the_joint_original_chart_germ_its_true_group_velocity_and_all_three_invariant_measured_traces
