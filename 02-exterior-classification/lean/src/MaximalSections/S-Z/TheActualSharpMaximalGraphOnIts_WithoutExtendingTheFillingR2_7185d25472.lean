import C30RTod5TheSameActualCorotatingCutRegraphsInTheLiteralCanonicalTensorOfItsOriginalOrSharplyDeformedSpacelikeSection

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E₂" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "K" => (RModel.prod I₂)

section
variable {Y:Type*}[TopologicalSpace Y][ChartedSpace E₂ Y][IsManifold I₂ ∞ Y]

set_option maxHeartbeats 0 in
theorem c30rTod5_the_same_local_retained_height_pays_its_own_normalized_all_angle_contact_recut_on_any_open_depth_window
    (D:Set ℝ)(Do:IsOpen D)(f:ℝ×Y→ℝ)(P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (Ps:ContMDiff K I₂ ∞ (fun w:ℝ×Y=>P w.1 w.2))
    (Ws:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (W₀:∀y,Φ (y,0)=y)(Wa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (B:ℝ)(B₀:0≤B):
    let V:Set (ℝ×Y):=D×ˢuniv
    let r:=fun z:ℝ×Y=>Real.exp (-z.1)
    let Q:=fun q:(ℝ×Y)×ℝ=>
      (q.1.1,P (-(Real.exp q.1.1*q.2)) (Φ (q.1.2,-q.2)))
    let H:=fun z:(ℝ×Y)×ℝ=>r z.1*f (Q z)
    let a:=-(B+1)
    let b:=B+1
    ContMDiffOn K RModel ∞ f V →
    (∀x∈V,|r x*f x|≤B) →
    (∀x∈V,∀s∈Ioo a b,s=H (x,s)→∃ d>0,HasDerivAt (fun z=>z-H (x,z)) d s) →
    ∃u:ℝ×Y→ℝ,ContMDiffOn K RModel ∞ u V ∧
      (∀x∈V,|r x*u x|≤B) ∧
      let A:=fun x:ℝ×Y=>(x.1,Φ (P (f x) x.2,r x*f x))
      let R:=fun x:ℝ×Y=>(x.1,P (-u x) (Φ (x.2,-(r x*u x))))
      EqOn (u∘A) f V ∧ EqOn (f∘R) u V :=by
  classical
  intro V r Q H a b fs hor trans
  let KT:=ModelWithCorners.prod K RModel
  have Vo:IsOpen V:=Do.prod isOpen_univ
  let L:Set ((ℝ×Y)×ℝ):=V×ˢuniv
  have Lo:IsOpen L:=Vo.prod isOpen_univ
  have t₁:ContMDiff KT RModel ∞ (fun z:(ℝ×Y)×ℝ=>z.1.1):=contMDiff_fst.comp contMDiff_fst
  have y₁:ContMDiff KT I₂ ∞ (fun z:(ℝ×Y)×ℝ=>z.1.2):=contMDiff_snd.comp contMDiff_fst
  have t₂:ContMDiff KT RModel ∞ (Prod.snd:(ℝ×Y)×ℝ→ℝ):=contMDiff_snd
  have ex:ContMDiff RModel RModel ∞ Real.exp:=contMDiff_iff_contDiff.mpr Real.contDiff_exp
  have nex:ContMDiff RModel RModel ∞ (fun y:ℝ=>Real.exp (-y)):=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp contDiff_id.neg)
  have qs:ContMDiff KT K ∞ Q:=by
    have w:=Ws.comp (y₁.prodMk t₂.neg)
    have v:ContMDiff KT RModel ∞ (fun z:(ℝ×Y)×ℝ=>Real.exp z.1.1*z.2):=(ex.comp t₁).mul t₂
    exact t₁.prodMk (Ps.comp (v.neg.prodMk w))
  have mk:MapsTo Q L V:=fun z Z=>⟨Z.1.1,mem_univ _⟩
  have hs:ContMDiffOn KT RModel ∞ H L:=
    (nex.comp t₁).contMDiffOn.mul (fs.comp qs.contMDiffOn mk)
  let F:=fun z:(ℝ×Y)×ℝ=>z.2-H z
  have Fs:ContMDiffOn KT RModel ∞ F L:=t₂.contMDiffOn.sub hs
  have hh (x:ℝ×Y)(X:x∈V)(s:ℝ):|H (x,s)|≤B:=hor (Q (x,s)) (mk ⟨X,mem_univ _⟩)
  have uniqueRoot(x:ℝ×Y)(X:x∈V):∃!t:ℝ,t∈Ioo a b ∧ t=H (x,t):=by
    have cont:Continuous (fun s:ℝ=>H (x,s)):=
      continuous_iff_continuousAt.mpr (fun s=>
        ((hs.contMDiffAt (Lo.mem_nhds ⟨X,mem_univ s⟩)).continuousAt).comp
          (continuous_const.prodMk continuous_id).continuousAt)
    exact actualGraph_bounded_stationary_height_meets_each_true_corotating_line_once
      (fun s:ℝ=>H (x,s)) id B B₀ cont.continuousOn (fun s _=>hh x X s) (fun s S z=>trans x X s S z)
  let v:=fun x:ℝ×Y=>if X:x∈V then Classical.choose (ExistsUnique.exists (uniqueRoot x X)) else 0
  have vR(x:ℝ×Y)(X:x∈V):v x∈Ioo a b ∧ v x=H (x,v x):=by
    simpa only [v,dite_eq_left X] using Classical.choose_spec (ExistsUnique.exists (uniqueRoot x X))
  have vr(x:ℝ×Y)(X:x∈V)(s:ℝ)(S:s∈Ioo a b)(Z:s=H (x,s)):s=v x:=
    ExistsUnique.unique (uniqueRoot x X) ⟨S,Z⟩ (vR x X)
  have vs:ContMDiffOn K RModel ∞ v V:=by
    intro x X
    let p:=extChartAt K x
    let N:Set (ℝ×E₂):=p.target∩p.symm ⁻¹' V
    have No:IsOpen N:=(continuousOn_extChartAt_symm (I:=K) x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) Vo
    have Xp:x∈p.source:=mem_extChartAt_source x
    have Yp:p x∈N:=⟨p.map_source Xp,by change p.symm (p x)∈V; rwa [p.left_inv Xp]⟩
    let g:=fun q:((ℝ×E₂)×ℝ)=>F (p.symm q.1,q.2)
    let u:=v∘p.symm
    have gs(y:ℝ×E₂)(hy:y∈N)(t:ℝ):ContDiffAt ℝ ∞ g (y,t):=by
      let I₀:=𝓘(ℝ,ℝ×E₂)
      have a:ContMDiffAt I₀ K ∞ p.symm y:=
        (contMDiffOn_extChartAt_symm (I:=K) x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hy.1)
      have b:ContMDiffAt (ModelWithCorners.prod I₀ RModel) KT ∞ (fun q:((ℝ×E₂)×ℝ)=>(p.symm q.1,q.2)) (y,t):=
        (a.comp (y,t) contMDiff_fst.contMDiffAt).prodMk contMDiff_snd.contMDiffAt
      have C: (p.symm y,t)∈L:=⟨hy.2,mem_univ t⟩
      have gD:=((Fs.contMDiffAt (Lo.mem_nhds C)).comp (y,t) b)
      have same:ContMDiffAt (𝓘(ℝ,(ℝ×E₂)×ℝ)) RModel ∞ g (y,t):=by
        dsimp only [I₀] at gD
        rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at gD
        exact gD
      exact contMDiffAt_iff_contDiffAt.mp same
    have cr(y:ℝ×E₂)(hy:y∈N):g (y,u y)=0:=sub_eq_zero.mpr (vR (p.symm y) hy.2).2
    have ur(y:ℝ×E₂)(hy:y∈N)(t:ℝ)(ht:t∈Ioo a b)(gr:g (y,t)=0):t=u y:=
      vr (p.symm y) hy.2 t ht (sub_eq_zero.mp gr)
    have pr(y:ℝ×E₂)(hy:y∈N):0<fderiv ℝ g (y,u y) (0,1):=by
      let vert:=ContinuousLinearMap.inr ℝ (ℝ×E₂) ℝ
      have J:HasFDerivAt (fun t:ℝ=>(y,t)) vert (u y):=by
        have d:HasFDerivAt (fun t:ℝ=>(y,0)+vert t) vert (u y):=vert.hasFDerivAt.const_add _
        exact d.congr_of_eventuallyEq (Eventually.of_forall (fun t=>by simp [vert]))
      have gd:=(((gs y hy (u y)).differentiableAt (by simp)).hasFDerivAt.comp (u y) J).hasDerivAt
      obtain ⟨d,dp,dH⟩:=trans (p.symm y) hy.2 (u y) (vR (p.symm y) hy.2).1 (vR (p.symm y) hy.2).2
      have Jd:deriv (fun t=>t-H (p.symm y,t)) (u y)=fderiv ℝ g (y,u y) (0,1):=gd.deriv
      have et:fderiv ℝ g (y,u y) (0,1)=d:=Jd.symm.trans dH.deriv
      exact et.symm ▸ dp
    have U:=actualGraph_unique_true_corotating_contact_is_smooth_over_its_same_receiving_strip g u N No a b
      (fun y hy=>(vR (p.symm y) hy.2).1) (fun y hy=>gs y hy (u y)) cr ur pr
    have Ux:ContMDiffAt K RModel ∞ (u∘p) x:=
      (contMDiffAt_iff_contDiffAt.mpr (U.contDiffAt (No.mem_nhds Yp))).comp x
        (contMDiffAt_extChartAt' (by simpa only [p,extChartAt_source] using Xp))
    have Eq:v=ᶠ[𝓝 x]u∘p:=((isOpen_extChartAt_source x).eventually_mem Xp).mono
      (fun y hy=>by change v y=v (p.symm (p y)); rw [p.left_inv hy])
    exact (Ux.congr_of_eventuallyEq Eq).contMDiffWithinAt
  let u:=fun z:ℝ×Y=>Real.exp z.1*v z
  have us:ContMDiffOn K RModel ∞ u V:=(ex.comp contMDiff_fst).contMDiffOn.mul vs
  have inv(z:ℝ×Y):r z*Real.exp z.1=1:=by
    change Real.exp (-z.1)*Real.exp z.1=1
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have ru(z:ℝ×Y):r z*u z=v z:=by
    change r z*(Real.exp z.1*v z)=v z
    rw [←mul_assoc,inv,one_mul]
  have rf(z:ℝ×Y):Real.exp z.1*(r z*f z)=f z:=by
    rw [←mul_assoc,mul_comm (Real.exp z.1),inv,one_mul]
  refine ⟨u,us,fun x X=>by rw [ru,(vR x X).2];exact hh x X (v x),?_⟩
  intro A R
  have mA:MapsTo A V V:=fun x X=>⟨X.1,mem_univ _⟩
  have mR:MapsTo R V V:=fun x X=>⟨X.1,mem_univ _⟩
  have qR(x:ℝ×Y):Q (x,v x)=R x:=by
    apply Prod.ext
    · rfl
    change P (-(Real.exp x.1*v x)) (Φ (x.2,-v x))=
      P (-u x) (Φ (x.2,-(r x*u x)))
    rw [ru]
  refine ⟨?_,?_⟩
  · intro x X
    have rt:r (A x)=r x:=rfl
    have QA:Q (A x,r x*f x)=x:=by
      apply Prod.ext
      · rfl
      change P (-(Real.exp x.1*(r x*f x)))
        (Φ (Φ (P (f x) x.2,r x*f x),-(r x*f x)))=x.2
      rw [rf,←Wa,add_neg_cancel,W₀,←Pa,neg_add_cancel,P₀]
    have hr:=hor x X
    have hI:r x*f x∈Ioo a b:=by
      have v':=abs_le.mp hr
      change -(B+1)<r x*f x ∧ r x*f x<B+1
      constructor <;> linarith only [v'.1,v'.2]
    have root:r x*f x=H (A x,r x*f x):=by
      change _=r (A x)*f (Q (A x,r x*f x))
      rw [rt,QA]
    have uq:=vr (A x) (mA X) (r x*f x) hI root
    change Real.exp x.1*v (A x)=f x
    rw [←uq,rf]
  · intro x X
    apply (mul_left_cancel₀ (Real.exp_pos (-x.1)).ne')
    change r x*f (R x)=r x*u x
    calc
      r x*f (R x)=r x*f (Q (x,v x)):=by rw [qR]
      _=v x:=(vR x X).2.symm
      _=r x*u x:=(ru x).symm

end

section
variable {Y:Type*}[TopologicalSpace Y][ChartedSpace E₂ Y][IsManifold I₂ ∞ Y]
  [CompactSpace Y][PreconnectedSpace Y][Nonempty Y]

set_option maxHeartbeats 0 in
theorem c30rTod5_the_same_local_retained_height_regraphs_over_every_angle_from_its_true_timelike_contact_on_any_open_depth_window
    (D:Set ℝ)(Do:IsOpen D)(f:ℝ×Y→ℝ)(P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (Ps:ContMDiff K I₂ ∞ (fun w:ℝ×Y=>P w.1 w.2))
    (Ws:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (W₀:∀y,Φ (y,0)=y)(Wa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (B:ℝ)(B₀:0≤B):
    let V:Set (ℝ×Y):=D×ˢuniv
    let r:=fun d:ℝ=>Real.exp (-d)
    let A₀:=fun d:ℝ=>fun y:Y=>Φ (P (f (d,y)) y,r d*f (d,y))
    let c:=fun d:ℝ=>fun y:Y=>fun t:ℝ=>P (-t) (Φ (A₀ d y,-(r d*t)))
    let a:=fun d:ℝ=>fun y:Y=>deriv (fun t=>f (d,c d y t)) (f (d,y))
    ContMDiffOn K RModel ∞ f V →
    (∀x∈V,|r x.1*f x|≤B) →
    (∀d∈D,∀y:Y,a d y≠1) →
    ∃u:ℝ×Y→ℝ,ContMDiffOn K RModel ∞ u V ∧
      (∀x∈V,|r x.1*u x|≤B) ∧
      let A:=fun x:ℝ×Y=>(x.1,A₀ x.1 x.2)
      let R:=fun x:ℝ×Y=>(x.1,P (-u x) (Φ (x.2,-(r x.1*u x))))
      EqOn (u∘A) f V ∧ EqOn (f∘R) u V:=by
  intro V r A₀ c a fs bound geometry
  have positive (d:ℝ)(inside:d∈D)(y:Y):
      ∃s>0,HasDerivAt (fun t=>t-f (d,c d y t)) s (f (d,y)):=by
    let fd:=fun z:Y=>f (d,z)
    have joined:ContMDiff I₂ K ∞ (fun z:Y=>(d,z)):=contMDiff_const.prodMk contMDiff_id
    have ft:ContMDiff I₂ RModel ∞ fd:=contMDiffOn_univ.mp
      (fs.comp joined.contMDiffOn (fun z _=>⟨inside,mem_univ z⟩))
    have av:ContMDiff I₂ I₂ ∞ (A₀ d):=
      Ws.comp ((Ps.comp (ft.prodMk contMDiff_id)).prodMk (contMDiff_const.mul ft))
    let KT:=ModelWithCorners.prod I₂ RModel
    have tv:ContMDiff KT RModel ∞ (Prod.snd:Y×ℝ→ℝ):=contMDiff_snd
    have ca:ContMDiff KT I₂ ∞ (fun z:Y×ℝ=>c d z.1 z.2):=
      Ps.comp (tv.neg.prodMk (Ws.comp ((av.comp contMDiff_fst).prodMk (contMDiff_const.mul tv).neg)))
    have hd:ContMDiff KT RModel ∞ (fun z:Y×ℝ=>f (d,c d z.1 z.2)):=ft.comp ca
    have p₁:=c30rTod5_the_actual_joint_smooth_angular_height_has_one_continuous_time_derivative_on_its_original_moving_contact_section
      (fun z:Y×ℝ=>f (d,c d z.1 z.2)) hd fd ft.continuous
    have hzero(θ:Y):c d θ (fd θ)=θ:=by
      change P (-fd θ) (Φ (Φ (P (fd θ) θ,r d*fd θ),-(r d*fd θ)))=θ
      rw [←Wa,add_neg_cancel,W₀,←Pa,neg_add_cancel,P₀]
    have nt(θ:Y):a d θ≠1:=geometry d inside θ
    exact c30rTod5_the_original_compact_connected_angle_fixes_the_contact_derivative_sign_from_its_actual_maximum_height
      fd ft.continuous (c d) hzero (a d) p₁.1 p₁.2 nt y
  refine c30rTod5_the_same_local_retained_height_pays_its_own_normalized_all_angle_contact_recut_on_any_open_depth_window
    D Do f P Φ Ps Ws P₀ Pa W₀ Wa B B₀ fs bound ?_
  intro x X s S root
  let d:=x.1
  let t:=Real.exp d*s
  let θ:=P (-t) (Φ (x.2,-s))
  have dd:d∈D:=X.1
  have rp:0<r d:=Real.exp_pos _
  have inter:r d*Real.exp d=1:=by
    change Real.exp (-d)*Real.exp d=1
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have rt:r d*t=s:=by dsimp only [t];rw [←mul_assoc,inter,one_mul]
  change s=r d*f (d,θ) at root
  have ft:f (d,θ)=t:=mul_left_cancel₀ rp.ne' (root.symm.trans rt.symm)
  have A:A₀ d θ=x.2:=by
    change Φ (P (f (d,θ)) (P (-t) (Φ (x.2,-s))),r d*f (d,θ))=x.2
    rw [ft,rt,←Pa,add_neg_cancel,P₀,←Wa,neg_add_cancel,W₀]
  let h:=fun w:ℝ=>f (d,P (-w) (Φ (x.2,-(r d*w))))
  obtain ⟨p,pp,pi⟩:=positive d dd θ
  have hd:HasDerivAt (fun w=>w-h w) p t:=by
    simpa only [c,A,ft,h] using pi
  have ts:s/r d=t:=by rw [div_eq_iff rp.ne',mul_comm,rt]
  have H:=c30rTod5_the_true_positive_material_radius_time_renormalization_keeps_the_same_vertical_contact_derivative
    h (r d) s p rp (ts.symm ▸ hd)
  refine ⟨p,pp,H.congr_of_eventuallyEq (Eventually.of_forall (fun z=>?_))⟩
  have v:r d*(z/r d)=z:=by field_simp [rp.ne']
  have o:Real.exp d*z=z/r d:=by
    apply (mul_left_cancel₀ rp.ne')
    rw [←mul_assoc,inter,one_mul,v]
  change z-r d*f (d,P (-(Real.exp d*z)) (Φ (x.2,-z))) = z-r d*h (z/r d)
  rw [o]
  dsimp only [h]
  rw [v]

end
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_local_retained_height_pays_its_own_normalized_all_angle_contact_recut_on_any_open_depth_window
#print axioms EMClassification.Tod4.c30rTod5_the_same_local_retained_height_regraphs_over_every_angle_from_its_true_timelike_contact_on_any_open_depth_window

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "K" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 [CompactSpace C][PreconnectedSpace C][Nonempty C]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- For the same actual spacelike section the unscaled physical
vertical test is timelike at every true contact. The full original
material flight identifies this curve with the stationary product
before any recut is selected. A unit time slope at a contact is
then impossible; the compact angular maximum gives the correct
sign, yielding one smooth, depth-preserving recut. -/
theorem c30rTod5_the_actual_late_compact_sharp_section_has_its_own_unchanged_fixed_alpha_recut_on_each_retained_open_depth_window
    (N:RestActualOriginalPhysicalEndReceipt H τ)(g:MetricField M)(T:M→ℝ)
    (time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (k:OpenPartialHomeomorph Q (ℝ×C))(b δ:ℝ)(bd:Real.exp (-b)≤δ)
    (up:Bool)(P:ℝ→C→C)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(W:∀y:C,TangentSpace I₂ y)
    (Ps:ContMDiff K I₂ ∞ (fun z:ℝ×C=>P z.1 z.2))
    (Ws:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (Φ₀:∀y,Φ (y,0)=y)(Φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flowW:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (invariant:∀t y,Γ (Φ (y,t))=Γ y)
    (zero:∀d>b,∀θ:C,
      let p:=J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
      ∃h:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,h⟩ ∧ T p=0)
    (depth:Set ℝ)(depthOpen:IsOpen depth)(deep:depth⊆Ioi b)
    (Vtarget:(depth×ˢ(univ:Set C))⊆k.target)
    (O:Set Q)(Oo:IsOpen O)(retained:k.symm '' (depth×ˢ(univ:Set C))⊆O)
    (field:∀r∈Ioo (0:ℝ) δ,∀t:ℝ,∀y:C,∃ i:C,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
      g (X q) v v<0)
    (u:Q→ℝ)(B:ℝ)(B₀:0≤B):
    letI:=H.actualOrbitChartedSpace
    let V:Set (ℝ×C):=depth×ˢuniv
    let G:=fun (r t:ℝ)(y:C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    let σ:=orientedStationaryTime up 1
    let U:=fun q:Q=>(N.product (u q,q)).val
    let r:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*u (k.symm z)
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    ContMDiffOn K CutModel ∞ k.symm k.target→ContMDiffOn CutModel RModel ∞ u O→
    (∀z∈V,|r z.1*u (k.symm z)|≤B)→
    (∀z∈V,∀w:TangentSpace CutModel (k.symm z),
      let q:=k.symm z
      let v:=mfderiv CutModel STModel U q w
      0≤g (U q) v v) →
    ∃h:ℝ×C→ℝ,ContMDiffOn K RModel ∞ h V ∧
      (∀z∈V,|r z.1*h z|≤B) ∧
      let A:=fun z:ℝ×C=>(z.1,Φ (P (f z) z.2,r z.1*f z))
      let R:=fun z:ℝ×C=>(z.1,P (-h z) (Φ (z.2,-(r z.1*h z))))
      EqOn (h∘A) f V ∧ EqOn (f∘R) h V := by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro V G σ U r f physical kS uS size spacelike
  have ss:σ*σ=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have sA:|σ|=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have readT(t:ℝ):σ*t=orientedStationaryTime up t:=by cases up <;> simp [σ,orientedStationaryTime]
  have live:MapsTo k.symm V O:=fun z hz=>retained ⟨z,hz,rfl⟩
  have fs:ContMDiffOn K RModel ∞ f V:=contMDiffOn_const.mul (uS.comp (kS.mono Vtarget) live)
  have small(z:ℝ×C)(Z:z∈V):|r z.1*f z|≤B:=by
    change |r z.1*(σ*u (k.symm z))|≤B
    rw [mul_comm σ,←mul_assoc,abs_mul,sA,mul_one]
    exact size z Z
  refine c30rTod5_the_same_local_retained_height_regraphs_over_every_angle_from_its_true_timelike_contact_on_any_open_depth_window
    depth depthOpen f P Φ Ps Ws P₀ Pa Φ₀ Φa B B₀ fs small ?_
  intro d D y
  have dd:b<d:=deep D
  let t₀:=f (d,y)
  let α:=Φ (P t₀ y,r d*t₀)
  let yfun:=fun t:ℝ=>P (-t) (Φ (α,-(r d*t)))
  let Z:=fun t:ℝ=>(d,yfun t)
  let q:=fun t:ℝ=>k.symm (Z t)
  have zV : ∀t,Z t∈V:=fun t=>⟨D,mem_univ _⟩
  have contact:yfun t₀=y:=by
    dsimp only [yfun,α]
    rw [←Φa,add_neg_cancel,Φ₀,←Pa,neg_add_cancel,P₀]
  have atq : q t₀=k.symm (d,y):=congrArg k.symm (congrArg (Prod.mk d) contact)
  have tContact:σ*u (q t₀)=t₀:=by rw [atq]
  have vS:ContMDiff RModel I₂ ∞ (fun t:ℝ=>Φ (α,-(r d*t))):=
    Ws.comp (contMDiff_const.prodMk (contMDiff_const.mul contMDiff_id).neg)
  have yS:ContMDiff RModel I₂ ∞ yfun:=Ps.comp (contMDiff_id.neg.prodMk vS)
  have zS:ContMDiff RModel K ∞ Z:=contMDiff_const.prodMk yS
  have qS:ContMDiff RModel CutModel ∞ q:=
    contMDiffOn_univ.mp (kS.comp zS.contMDiffOn (fun t _=>Vtarget (zV t)))
  have qD:MDifferentiableAt RModel CutModel q t₀:=qS.mdifferentiableAt (by simp)
  let h₀:=fun q:Q=>σ*u q
  have hS:ContMDiff RModel RModel ∞ (fun t:ℝ=>h₀ (q t)):=contMDiff_const.mul
    (contMDiffOn_univ.mp (uS.comp qS.contMDiffOn (fun t _=>live (zV t))))
  have qW:DifferentiableAt ℝ (fun t:ℝ=>h₀ (q t)) t₀:=
    by
      have hC : ContDiff ℝ ∞ (fun t:ℝ=>h₀ (q t)):=contMDiff_iff_contDiff.mp hS
      exact hC.differentiable (by simp) t₀
  have dH:HasDerivAt (fun t:ℝ=>h₀ (q t)) (deriv (fun t:ℝ=>h₀ (q t)) t₀) t₀:=qW.hasDerivAt
  let L:=fun t:ℝ=>(N.product (σ*t,q t)).val
  let LC:=fun t:ℝ=>G (r d) t (Φ (α,-(r d*t)))
  have evt:L=LC:=by
    funext t
    dsimp only [L,q,Z,yfun,LC,r]
    rw [readT]
    exact (c30rTod5_every_real_fixed_alpha_test_line_has_its_exact_original_clock_and_material_event_before_choosing_any_height
      N T time k b δ bd up P J Γ Φ P₀ Pa invariant zero physical d dd α t).2.2.1
  have Rpos:r d∈Ioo (0:ℝ) δ:=
    ⟨Real.exp_pos _,(Real.exp_lt_exp.mpr (neg_lt_neg dd)).trans_le bd⟩
  obtain ⟨i,hi,m⟩:=field (r d) Rpos t₀ (Φ (α,-(r d*t₀)))
  have vel:=c30rTod5_the_unscaled_original_fixed_alpha_test_line_reads_the_actual_time_minus_radial_drift_column_at_every_true_time
    g J Γ Φ W Φ₀ Φa flowW i α (r d) t₀ hi m
  have neg:g (L t₀) (velocity L t₀) (velocity L t₀)<0:=by
    rw [evt]
    simpa only [LC,G] using vel.2.2.2
  have US:ContMDiffAt CutModel STModel ∞ U (q t₀):=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp _
      (N.productSmooth.contMDiffAt.comp _
        ((uS.contMDiffAt (Oo.mem_nhds (live (zV t₀)))).prodMk contMDiffAt_id))
  let ZG:=fun t:ℝ=>(N.product (σ*h₀ (q t),q t)).val
  have Gsame:ZG=U∘q:=by
    funext t
    change (N.product (σ*(σ*u (q t)),q t)).val=(N.product (u (q t),q t)).val
    rw [←mul_assoc,ss,one_mul]
  have ok:0≤g (ZG t₀) (velocity ZG t₀) (velocity ZG t₀):=by
    rw [Gsame]
    let qv:TangentSpace CutModel (q t₀):=mfderiv RModel CutModel q t₀ (1:ℝ)
    have dv:velocity (U∘q) t₀=mfderiv CutModel STModel U (q t₀) qv:=by
      change mfderiv RModel STModel (U∘q) t₀ (1:ℝ)=_
      rw [mfderiv_comp t₀ (US.mdifferentiableAt (by simp)) qD] <;> rfl
    rw [dv]
    exact spacelike (Z t₀) (zV t₀) qv
  exact c30rTod5_the_actual_timelike_test_curve_cannot_have_unit_graph_height_slope_on_its_original_spacelike_section
    N g q h₀ σ t₀ (deriv (fun t=>h₀ (q t)) t₀) tContact dH qD neg ok

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_late_compact_sharp_section_has_its_own_unchanged_fixed_alpha_recut_on_each_retained_open_depth_window
