import TOD4_TOD5_GRAPH_ACTUAL_EACH_COROTATING_STRIP_SMOOTHLY_REGRAPHS_SAME_BOUNDED_HEIGHT_R3
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import C30RTod5TheActualComparedCofinalEndGraphsHaveOneSmoothCorotatingPhysicalRegraphOnEveryFixedBufferedRoomR3
import C30RSeatEndsTheMatchedGlobalStationaryProductCarriesEachOriginalPhysicalModelZeroEventAlongItsEntireTrueTimeOrbitWithTheIdenticalParameterAndTheIdenticalMaterialLabel
import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
import C30RSeatEndsTheActualUnscaledStationaryExtremeCylinderHasItsOwnTimelikePhysicalTimeMinusRadiusTimesDriftAtEveryAngularLaunchWithItsLiteralCubicErrorForTheEntireErnstFamilyR4
import C30RTod5TheActualExtremeStationarySwitchUsesTheExactOldCorotatingFourColumnsInItsInstalledCylindricalTravelFrame
import TOD4_TOD5_GRAPH_ACTUAL_BOUNDED_STATIONARY_HEIGHT_OWNS_ONE_COROTATING_STRIP_GRAPH_R2
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import C30RTod5TheActualUnscaledExtremeTimeMinusDriftLegIsTheTrueVelocityOfItsOwnMovingAngularPathOnEitherOriginalPageR7


namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E₂" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "K" => (RModel.prod I₂)

variable {Y:Type*}[TopologicalSpace Y][ChartedSpace E₂ Y][IsManifold I₂ ∞ Y]

set_option backward.isDefEq.respectTransparency false in
theorem c30rTod5_the_true_positive_material_radius_time_renormalization_keeps_the_same_vertical_contact_derivative
    (h:ℝ→ℝ)(r s d:ℝ)(rp:0<r)
    (Q:HasDerivAt (fun t=>t-h t) d (s/r)):
    HasDerivAt (fun v=>v-r*h (v/r)) d s:=by
  have a:HasDerivAt (fun v:ℝ=>v/r) (1/r) s:=(hasDerivAt_id s).div_const r
  have b:HasDerivAt (fun v=>r*(v/r-h (v/r))) (r*(d*(1/r))) s:=
    by
      have ba : HasDerivAt (fun v : ℝ => v / r - h (v / r)) (d * (1/r)) s := by
        have der:= (Q.scomp s a).congr_of_eventuallyEq
          (show (fun v:ℝ=>v/r-h (v/r)) =ᶠ[𝓝 s] ((fun t:ℝ=>t-h t) ∘ (fun v:ℝ=>v/r)) from
            Eventually.of_forall (fun _=>rfl))
        simpa only [smul_eq_mul,mul_comm (1/r) d] using der
      exact ba.const_mul r
  rw [show r*(d*(1/r))=d by field_simp [rp.ne'] <;> ring] at b
  refine b.congr_of_eventuallyEq (Eventually.of_forall (fun v=>?_))
  have q:r*(v/r)=v:=by field_simp [rp.ne']
  change v-r*h (v/r)=r*(v/r-h (v/r))
  rw [mul_sub,q]

set_option maxHeartbeats 0 in
/-- The scalar crossing equation is written on the entire actual
angular body. Its normalized time is the physical radius times
the true clock, while the stationary old angular label may move
arbitrarily far along its smooth family during a short normalized
time interval. Only the parameters of the contact are localized;
its whole test line need not stay in any one angular chart. -/
theorem c30rTod5_the_true_normalized_angular_contact_of_one_actual_stationary_height_makes_its_own_smooth_all_angle_alpha_recut
    (d₀:ℝ)(f:ℝ×Y→ℝ)(P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (Ps:ContMDiff K I₂ ∞ (fun w:ℝ×Y=>P w.1 w.2))
    (Ws:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (W₀:∀y,Φ (y,0)=y)(Wa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (B:ℝ)(B₀:0≤B):
    let V:Set (ℝ×Y):=Ioi d₀×ˢuniv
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
  have Vo:IsOpen V:=isOpen_Ioi.prod isOpen_univ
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
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_positive_material_radius_time_renormalization_keeps_the_same_vertical_contact_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_true_normalized_angular_contact_of_one_actual_stationary_height_makes_its_own_smooth_all_angle_alpha_recut



namespace EMClassification.Tod4
open Set Function Filter Topology C30RSeatEnds ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace C][ChartedSpace Ω C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem c30rTod5_fixed_alpha_test_phase_reads_its_literal_coordinates(a:ℝ×ℝ×Ω):
    originalLinearPhaseReading (originalChargedNativePhaseVector a)=a:=by
  apply Prod.ext
  · simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
  · apply Prod.ext
    · simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    · ext <;> simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,
        chargedGaussianAngleProjection,axisRead,eAxis]

/-- This is the entire actual vertical test line, not a formula
conditional on already having chosen a graph intersection. Its
original affine time, angle on the original orbit, and the material
event all come from the same physical zero cut and actual flight. -/
theorem c30rTod5_every_real_fixed_alpha_test_line_has_its_exact_original_clock_and_material_event_before_choosing_any_height
    (N:RestActualOriginalPhysicalEndReceipt H τ)(time:M→ℝ)
    (clock:∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))
    (b δ:ℝ)(bd:Real.exp (-b)≤δ)
    (up:Bool)(P:ℝ→C→C)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)
    (P0:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (invariant:∀t y,Γ (Φ (y,t))=Γ y)
    (zero:∀d>b,∀θ:C,
      let p:=J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
      ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0):
    let G:=fun (r t:ℝ)(y:C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    ∀(d:ℝ),b<d→∀(α:C)(t:ℝ),
      let r:=Real.exp (-d)
      let η:=Φ (α,-(r*t))
      let q:=k.symm (d,P (-t) η)
      let v:=orientedStationaryTime up t
      let p:=N.product (v,q)
      time p.val=v ∧ H.actualOrbitProjection p=q ∧ p.val=G r t η ∧
      ∀i:C,η∈(chartAt Ω i).source →
        p.val=originalChargedScaledCorotatingEvent J i Γ Φ 1
          (originalChargedNativePhaseVector (t,r,(chartAt Ω i) η)):=by
  intro G eqv d hd α t r η q v p
  let θ:=P (-t) η
  let Z:=fun (s:ℝ)(y:C)=>J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))
  have rv:0<r:=Real.exp_pos _
  have rδ:r<δ:=(Real.exp_lt_exp.mpr (neg_lt_neg hd)).trans_le bd
  have tv:orientedStationaryTime up v=t:=by cases up <;> simp [v,orientedStationaryTime]
  have fold:P t θ=η:=by change P t (P (-t) η)=η;rw [←Pa,add_neg_cancel,P0]
  have rd:-Real.log r=d:=by dsimp only [r];rw [Real.log_exp,neg_neg]
  have rr:1/r=Real.exp d:=by dsimp only [r];rw [one_div,Real.exp_neg,inv_inv]
  have atZero:Z d θ=G r 0 θ:=by
    change J (Γ θ*r) (-Real.exp d,Φ (θ,d))=
      J (Γ (Φ (θ,-Real.log r))*r) (0-1/r,Φ (θ,-Real.log r))
    rw [rd,rr,zero_sub,invariant]
  have strip:((N.product (v,k.symm (d,θ))).val)=H.flow.eval v (Z d θ):=
    (the_true_zero_cut_of_each_final_physical_end_model_reads_the_identical_event_on_its_original_stationary_orbit_for_every_real_global_time
      N time clock b (fun d z=>k.symm (d,z)) Z zero d hd θ v).1
  have sh:=eqv r ⟨rv,rδ⟩ 0 v θ
  rw [zero_add,tv,fold] at sh
  have start:p.val=H.flow.eval v (G r 0 θ):=by
    rw [←atZero]
    exact strip
  have evt:p.val=G r t η:=start.trans sh.symm
  have pr:=N.product.symm_apply_apply (v,q)
  change N.product.symm p=(v,q) at pr
  rw [clock] at pr
  refine ⟨congrArg Prod.fst pr,congrArg Prod.snd pr,evt,?_⟩
  intro i I
  change p.val=originalChargedScaledCorotatingEvent J i Γ Φ 1 (originalChargedNativePhaseVector (t,r,chartAt Ω i η))
  rw [evt]
  unfold originalChargedScaledCorotatingEvent
  rw [c30rTod5_fixed_alpha_test_phase_reads_its_literal_coordinates]
  simp only [one_mul,div_one]
  rw [(chartAt Ω i).left_inv I]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_real_fixed_alpha_test_line_has_its_exact_original_clock_and_material_event_before_choosing_any_height



namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel

variable {M C : Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- At every actual base time of the same fixed alpha line, its
velocity is the genuine time minus radial drift column. Only a
local angular chart at that material event is used for the
derivative, while the physical line remains the original writer
at all times, without moving its zero clock to the graph. -/
theorem c30rTod5_the_unscaled_original_fixed_alpha_test_line_reads_the_actual_time_minus_radial_drift_column_at_every_true_time
    (g:MetricField M)(j:ℝ→ℝ×C→M)
    (Γ:C→ℝ)(Φ:C×ℝ→C)(W:∀y:C,TangentSpace I₂ y)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (integral:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (i α:C)(r t₀:ℝ)(ys:Φ (α,-(r*t₀))∈(chartAt Ω i).source):
    let y:=Φ (α,-(r*t₀))
    let e:=chartAt Ω i
    let q:=originalChargedNativePhaseVector (t₀,r,e y)
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ 1
    let w:Ω:=mfderiv I₂ I₂ e y (W y)
    let v:=originalSharpExtremeTimeMinusDriftTangent r w
    let b:=mfderiv NativeSpaceTimeModel STModel X q v
    let c (t:ℝ):M:=
      let a:=Φ (Φ (α,-(r*t)),-Real.log r)
      j (Γ a*r) (t-1/r,a)
    g (X q) b b<0 →
      c t₀=X q ∧ MDifferentiableAt RModel STModel c t₀ ∧ velocity c t₀=b ∧
      g (c t₀) (velocity c t₀) (velocity c t₀)<0:=by
  classical
  intro y e q X w v b c neg
  have xd:MDifferentiableAt NativeSpaceTimeModel STModel X q:=by
    by_contra hn
    have zz:b=0:=by change mfderiv NativeSpaceTimeModel STModel X q v=0;rw [mfderiv_zero_of_not_mdifferentiableAt hn];rfl
    simpa only [zz,map_zero,ContinuousLinearMap.zero_apply,lt_irrefl] using neg
  let φ (s:ℝ):C:=Φ (y,s)
  let ξ:ℝ→Ω:=e∘φ
  have φD:=integral y 0
  have φ₀:φ 0=y:=zero y
  have es:MDifferentiableAt I₂ I₂ e (φ 0):=by
    rw [φ₀]
    exact ((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)).contMDiffAt (e.open_source.mem_nhds ys)).mdifferentiableAt (by simp)
  have ξd:DifferentiableAt ℝ ξ 0:=mdifferentiableAt_iff_differentiableAt.mp (es.comp 0 φD.mdifferentiableAt)
  have cl:fderiv ℝ ξ 0 (1:ℝ)=w:=by
    have hd:=mfderiv_comp_apply 0 es φD.mdifferentiableAt (1:ℝ)
    have vel : (mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=W y:=by
      have h := DFunLike.congr_fun (integral y 0).mfderiv (1:ℝ)
      change mfderiv RModel I₂ φ 0 (1:ℝ)=(1:ℝ) • W (Φ (y,0)) at h
      have h' : (mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=(W (Φ (y,0)):Ω):=by
        simpa only [one_smul] using h
      exact h'.trans (congrArg (fun x:C=>(W x:Ω)) (zero y))
    have hξ : fderiv ℝ ξ 0 (1:ℝ)=(mfderiv RModel I₂ ξ 0 (1:ℝ):Ω):=by
      rw [mfderiv_eq_fderiv] <;> rfl
    change (mfderiv RModel I₂ ξ 0 (1:ℝ):Ω) =
      (mfderiv I₂ I₂ e (φ 0) ((mfderiv RModel I₂ φ 0 (1:ℝ)):Ω):Ω) at hd
    have hv : (mfderiv I₂ I₂ e (φ 0) ((mfderiv RModel I₂ φ 0 (1:ℝ)):Ω):Ω) =
        (mfderiv I₂ I₂ e (φ 0) (W y):Ω) :=
      congrArg (fun u:Ω=>(mfderiv I₂ I₂ e (φ 0) u:Ω)) vel
    have hw : (mfderiv I₂ I₂ e (φ 0) (W y):Ω)=w:=
      congrArg (fun t:C=>(mfderiv I₂ I₂ e t (W y):Ω)) φ₀
    exact hξ.trans (hd.trans (hv.trans hw))
  let L:ℝ×ℝ×Ω→L[ℝ]E:=c30rTod5CanonicalTravelSlots.symm
  have Lread:∀p:ℝ×ℝ×Ω,L p=originalChargedNativePhaseVector p:=by
    intro p
    apply PiLp.ext
    intro i₀
    fin_cases i₀ <;> simp [L,c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis] <;> rfl
  have unL:∀p:ℝ×ℝ×Ω,originalLinearPhaseReading (L p)=p:=by
    intro p
    change c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm p)=p
    exact c30rTod5CanonicalTravelSlots.apply_symm_apply p
  let a(t:ℝ):E:=L (t,r,ξ (-r*(t-t₀)))
  have a₀:a t₀=q:=by
    change L (t₀,r,e (φ (-r*(t₀-t₀))))=q
    rw [sub_self,mul_zero,φ₀,Lread]
  have pD:HasDerivAt (fun t:ℝ=>ξ (-r*(t-t₀))) ((-r) • w) t₀:=by
    have hh:HasDerivAt (fun t:ℝ=>-r*(t-t₀)) (-r) t₀:=by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t₀).sub_const t₀).const_mul (-r)
    have xD:HasFDerivAt ξ (fderiv ℝ ξ 0) (-r*(t₀-t₀)):=by
      simpa only [sub_self,mul_zero] using ξd.hasFDerivAt
    have z:(fderiv ℝ ξ 0) (-r)=(-r) • w:=by
      have h:=(fderiv ℝ ξ 0).map_smul (-r) (1:ℝ)
      rw [smul_eq_mul,mul_one,cl] at h
      exact h
    rw [←z]
    exact xD.comp_hasDerivAt t₀ hh
  have Aq:HasDerivAt a v t₀:=by
    have col:L (1,0,(-r) • w)=v:=by
      change L (1,0,(-r) • w)=originalChargedNativePhaseVector (1,0,-r • w)
      rw [Lread]
    rw [←col]
    exact L.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_id t₀).prodMk ((hasDerivAt_const t₀ r).prodMk pD))
  have Yc:ContinuousAt (fun t:ℝ=>φ (-r*(t-t₀))) t₀:=by
    have cd:ContinuousAt (fun t:ℝ=>-r*(t-t₀)) t₀:=by fun_prop
    have fc:ContinuousAt φ 0:=φD.mdifferentiableAt.continuousAt
    exact fc.comp_of_eq cd (by simp)
  have yy:∀ᶠ t:ℝ in 𝓝 t₀,φ (-r*(t-t₀))∈e.source:=
    Yc (e.open_source.mem_nhds (by change φ (-r*(t₀-t₀))∈e.source;rw [sub_self,mul_zero,φ₀];exact ys))
  have angle(t:ℝ):φ (-r*(t-t₀))=Φ (α,-(r*t)):=by
    change Φ (Φ (α,-(r*t₀)),-r*(t-t₀))=Φ (α,-(r*t))
    rw [←add]
    exact congrArg (fun s:ℝ=>Φ (α,s)) (by ring)
  have germ:c=ᶠ[𝓝 t₀] X∘a:=by
    filter_upwards [yy] with t ht
    change c t=originalChargedScaledCorotatingEvent j i Γ Φ 1 (L (t,r,ξ (-r*(t-t₀))))
    unfold originalChargedScaledCorotatingEvent
    rw [unL]
    dsimp only [ξ,Function.comp_apply,one_mul,div_one]
    rw [e.left_inv ht,angle]
    simp only [c,one_mul,div_one]
  have xa:MDifferentiableAt NativeSpaceTimeModel STModel X (a t₀):=a₀.symm ▸ xd
  have ds:MDifferentiableAt RModel STModel c t₀:=
    (xa.comp t₀ Aq.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq germ
  have vv:velocity c t₀=b:=by
    change mfderiv RModel STModel c t₀ (1:ℝ)=_
    rw [germ.mfderiv_eq,mfderiv_comp t₀ xa Aq.differentiableAt.mdifferentiableAt]
    change mfderiv NativeSpaceTimeModel STModel X (a t₀) (mfderiv RModel NativeSpaceTimeModel a t₀ (1:ℝ))=_
    rw [mfderiv_eq_fderiv,Aq.hasFDerivAt.fderiv]
    change mfderiv NativeSpaceTimeModel STModel X (a t₀) ((1:ℝ) • v)=_
    rw [one_smul,a₀]
  have atP:c t₀=X q:=germ.eq_of_nhds.trans (congrArg X a₀)
  exact ⟨atP,ds,vv,by rw [atP,vv];exact neg⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unscaled_original_fixed_alpha_test_line_reads_the_actual_time_minus_radial_drift_column_at_every_true_time



namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- A true corotating time-one vector cannot have the same time
component as the corresponding tangent of a spacelike graph with
the same written angular velocity. This uses the actual two
squares in the same physical matrix and no sign of its Killing
vector. -/
theorem c30rTod5_a_true_timelike_vertical_and_the_actual_spacelike_graph_tangent_cannot_have_the_same_measured_time_component
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (a:ℝ)(w:E)(G:(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ)
    (vertical:G (1,w) (1,w)<0)(graph:0≤G (a,w) (a,w)):a≠1:=by
  intro r
  rw [r] at graph
  exact vertical.not_ge graph

/-- The graph partition at fixed genuine radius has the original
compact connected angular body. The transversality speed never
vanishes because the vertical and the graph tangent have
incompatible causal squares. At an actual angular height maximum
its time direction is increasing, so the sign is the same at
every other angle of that same physical section. -/
theorem c30rTod5_the_original_compact_connected_angle_fixes_the_contact_derivative_sign_from_its_actual_maximum_height
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y][PreconnectedSpace Y][Nonempty Y]
    (f:Y→ℝ)(F:Continuous f)(c:Y→ℝ→Y)(root:∀y,c y (f y)=y)
    (a:Y→ℝ)(ac:Continuous a)
    (velocity:∀y,HasDerivAt (fun t=>f (c y t)) (a y) (f y))
    (transverse:∀y,a y≠1):
    ∀y,∃d>0,HasDerivAt (fun t=>t-f (c y t)) d (f y):=by
  obtain ⟨m,_,maximal⟩:=(isCompact_univ (X:=Y)).exists_isMaxOn Set.univ_nonempty F.continuousOn
  have maxp(y:Y):f y≤f m:=maximal (mem_univ y)
  let z:=fun t:ℝ=>f (c m t)-f m
  have z₀:z (f m)=0:=by simp only [z,root,sub_self]
  have zs:HasDerivAt z (a m) (f m):=(velocity m).sub_const _
  have am:a m≤0:=by
    by_contra! h
    obtain ⟨t,T⟩:=(actualGraph_positive_true_vertical_root_has_oriented_one_sided_signs z (f m) (a m) z₀ h zs).2.exists
    exact (sub_nonpos.mpr (maxp (c m t))).not_gt T
  let d:=fun y:Y=>1-a y
  have dc:Continuous d:=continuous_const.sub ac
  have dn(y:Y):d y≠0:=fun Z=>transverse y (by
    change 1-a y=0 at Z
    linarith only [Z])
  have posm:0<d m:=by change 0<1-a m;linarith only [am]
  have dp(y:Y):0<d y:=by
    by_contra! h
    obtain ⟨q,_,dq⟩:=(isPreconnected_univ.image d dc.continuousOn).Icc_subset
      (mem_image_of_mem d (mem_univ y)) (mem_image_of_mem d (mem_univ m)) ⟨h,posm.le⟩
    exact dn q dq
  intro y
  exact ⟨d y,dp y,(hasDerivAt_id (f y)).sub (velocity y)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_timelike_vertical_and_the_actual_spacelike_graph_tangent_cannot_have_the_same_measured_time_component
#print axioms EMClassification.Tod4.c30rTod5_the_original_compact_connected_angle_fixes_the_contact_derivative_sign_from_its_actual_maximum_height



namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- At fixed depth the tested angular height is jointly smooth.
Its genuine vertical derivative, evaluated at the old contact
time, is one continuous scalar on the whole original angle,
although the moving test line need not stay in a single chart. -/
theorem c30rTod5_the_actual_joint_smooth_angular_height_has_one_continuous_time_derivative_on_its_original_moving_contact_section
    (F:C×ℝ→ℝ)(Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) RModel ∞ F)
    (t:C→ℝ)(tc:Continuous t):
    let a:=fun y:C=>deriv (fun s=>F (y,s)) (t y)
    Continuous a ∧ ∀y,HasDerivAt (fun s=>F (y,s)) (a y) (t y):=by
  intro a
  let e (i:C):=extChartAt I₂ i
  let g (i:C):Ω×ℝ→ℝ:=fun z=>F ((e i).symm z.1,z.2)
  have gd (i:C)(v:Ω)(V:v∈(e i).target)(s:ℝ):ContDiffAt ℝ ∞ (g i) (v,s):=by
    have c:ContMDiffAt I₂ I₂ ∞ (e i).symm v:=
      (contMDiffOn_extChartAt_symm (I:=I₂) i).contMDiffAt ((isOpen_extChartAt_target i).mem_nhds V)
    have pair:ContMDiffAt (ModelWithCorners.prod I₂ RModel) (ModelWithCorners.prod I₂ RModel) ∞
        (fun z:Ω×ℝ=>((e i).symm z.1,z.2)) (v,s):=
      (c.comp (v,s) contMDiff_fst.contMDiffAt).prodMk contMDiff_snd.contMDiffAt
    have gs:=Fs.contMDiffAt.comp (v,s) pair
    have self:ContMDiffAt (𝓘(ℝ,Ω×ℝ)) RModel ∞ (g i) (v,s):=by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at gs
      exact gs
    exact contMDiffAt_iff_contDiffAt.mp self
  have line (i y:C)(Y:y∈(e i).source)(s:ℝ):
      HasDerivAt (fun s=>F (y,s)) (fderiv ℝ (g i) (e i y,s) (0,1)) s:=by
    let L:ℝ→L[ℝ](Ω×ℝ):=ContinuousLinearMap.inr ℝ Ω ℝ
    have j:HasFDerivAt (fun u:ℝ=>(e i y,u)) L s:=by
      have p:HasFDerivAt (fun u:ℝ=>(e i y,0)+L u) L s:=L.hasFDerivAt.const_add _
      exact p.congr_of_eventuallyEq (Eventually.of_forall (fun u=>by simp [L]))
    have D:=(((gd i (e i y) ((e i).map_source Y) s).differentiableAt (by simp)).hasFDerivAt.comp s j).hasDerivAt
    change HasDerivAt (fun u=>F ((e i).symm (e i y),u)) (fderiv ℝ (g i) (e i y,s) (0,1)) s at D
    rwa [(e i).left_inv Y] at D
  refine ⟨?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    let i:=y
    have Y:y∈(e i).source:=mem_extChartAt_source i
    have ny : ∀ᶠ w:C in 𝓝 y,w∈(e i).source :=(isOpen_extChartAt_source i).mem_nhds Y
    let v:=fun w:C=>(e i w,t w)
    have vd:ContinuousAt v y:=
      ((continuousOn_extChartAt (I:=I₂) i).continuousAt ny).prodMk tc.continuousAt
    let d:=fun w:Ω×ℝ=>fderiv ℝ (g i) w (0,1)
    have dc:ContinuousAt d (v y):=
      ((gd i (e i y) ((e i).map_source Y) (t y)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    have eq:a=ᶠ[𝓝 y]d∘v:=ny.mono (fun q Q=>(line i q Q (t q)).deriv)
    exact (dc.comp vd).congr_of_eventuallyEq eq
  · intro y
    have d:=line y y (mem_extChartAt_source y) (t y)
    change HasDerivAt (fun s=>F (y,s)) (deriv (fun s=>F (y,s)) (t y)) (t y)
    exact d.deriv.symm ▸ d

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_joint_smooth_angular_height_has_one_continuous_time_derivative_on_its_original_moving_contact_section



namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

local notation "Q" => C30RBase H

/-- If the time derivative were one at a contact, the genuine test
curve and the curve written by the very same height over the
very same moving orbit would have equal physical speeds. Their
actual incompatible squared lengths exclude this. Neither a time
orientation of an auxiliary normal nor a timelike stationary
Killing vector is needed. -/
theorem c30rTod5_the_actual_timelike_test_curve_cannot_have_unit_graph_height_slope_on_its_original_spacelike_section
    (N:RestActualOriginalPhysicalEndReceipt H τ)(g:MetricField M)
    (q:ℝ→Q)(f:Q→ℝ)(κ t₀ a:ℝ)
    (contact:f (q t₀)=t₀)
    (da:HasDerivAt (fun t=>f (q t)) a t₀):
    letI:=H.actualOrbitChartedSpace
    MDifferentiableAt RModel CutModel q t₀ →
    let L:=fun t:ℝ=>(N.product (κ*t,q t)).val
    let U:=fun t:ℝ=>(N.product (κ*f (q t),q t)).val
    g (L t₀) (velocity L t₀) (velocity L t₀)<0 →
    0≤g (U t₀) (velocity U t₀) (velocity U t₀) →
    a≠1:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro qD L U neg nonzero bad
  let X:ℝ×Q→M:=fun p=>(N.product p).val
  have xs:ContMDiff (RModel.prod CutModel) STModel ∞ X:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp N.productSmooth
  let A:=fun t:ℝ=>(κ*t,q t)
  let B:=fun t:ℝ=>(κ*f (q t),q t)
  have same:A t₀=B t₀:=by simp only [A,B,contact]
  have dA:HasDerivAt (fun t:ℝ=>κ*t) κ t₀:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t₀).const_mul κ
  have dB:HasDerivAt (fun t:ℝ=>κ*f (q t)) κ t₀:=by
    simpa only [bad,mul_one] using da.const_mul κ
  have aD:=dA.differentiableAt.mdifferentiableAt
  have bD:=dB.differentiableAt.mdifferentiableAt
  have DA:MDifferentiableAt RModel (RModel.prod CutModel) A t₀:=aD.prodMk qD
  have DB:MDifferentiableAt RModel (RModel.prod CutModel) B t₀:=bD.prodMk qD
  have row:mfderiv RModel RModel (fun t:ℝ=>κ*t) t₀=
      mfderiv RModel RModel (fun t:ℝ=>κ*f (q t)) t₀:=by
    rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv,dA.hasFDerivAt.fderiv,dB.hasFDerivAt.fderiv]
  have col:mfderiv RModel (RModel.prod CutModel) A t₀=
      mfderiv RModel (RModel.prod CutModel) B t₀:=by
    change mfderiv RModel (RModel.prod CutModel) (fun t:ℝ=>(κ*t,q t)) t₀=
      mfderiv RModel (RModel.prod CutModel) (fun t:ℝ=>(κ*f (q t),q t)) t₀
    rw [mfderiv_prodMk aD qD,mfderiv_prodMk bD qD,row] <;> rfl
  have v:velocity L t₀=velocity U t₀:=by
    change mfderiv RModel STModel (X∘A) t₀ (1:ℝ)=
      mfderiv RModel STModel (X∘B) t₀ (1:ℝ)
    rw [mfderiv_comp t₀ (xs.mdifferentiableAt (by simp)) DA,
      mfderiv_comp t₀ (xs.mdifferentiableAt (by simp)) DB,same,col] <;> rfl
  have p:L t₀=U t₀:=congrArg X same
  rw [p,v] at neg
  exact neg.not_ge nonzero

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_timelike_test_curve_cannot_have_unit_graph_height_slope_on_its_original_spacelike_section



namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "K" => (RModel.prod I₂)
variable {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
  [CompactSpace Y][PreconnectedSpace Y][Nonempty Y]

set_option maxHeartbeats 0 in
/-- The compact genuine depth cross-section fixes the sign of the
contact velocity, without assuming the original stationary
Killing vector is timelike. Hence the same absolute graph height
has its smooth all-angle physical alpha recut from the actual
timelike test velocity and the spacelike tangent it crosses. -/
theorem c30rTod5_the_actual_timelike_fixed_alpha_lines_and_the_same_spacelike_stationary_graph_make_its_own_normalized_smooth_recut
    (d₀:ℝ)(f:ℝ×Y→ℝ)(P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (Ps:ContMDiff K I₂ ∞ (fun w:ℝ×Y=>P w.1 w.2))
    (Ws:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (W₀:∀y,Φ (y,0)=y)(Wa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (B:ℝ)(B₀:0≤B):
    let V:Set (ℝ×Y):=Ioi d₀×ˢuniv
    let r:=fun d:ℝ=>Real.exp (-d)
    let A₀:=fun d:ℝ=>fun y:Y=>Φ (P (f (d,y)) y,r d*f (d,y))
    let c:=fun d:ℝ=>fun y:Y=>fun t:ℝ=>P (-t) (Φ (A₀ d y,-(r d*t)))
    let a:=fun d:ℝ=>fun y:Y=>deriv (fun t=>f (d,c d y t)) (f (d,y))
    ContMDiffOn K RModel ∞ f V →
    (∀x∈V,|r x.1*f x|≤B) →
    (∀d>d₀,∀y:Y,a d y≠1) →
    ∃u:ℝ×Y→ℝ,ContMDiffOn K RModel ∞ u V ∧
      (∀x∈V,|r x.1*u x|≤B) ∧
      let A:=fun x:ℝ×Y=>(x.1,A₀ x.1 x.2)
      let R:=fun x:ℝ×Y=>(x.1,P (-u x) (Φ (x.2,-(r x.1*u x))))
      EqOn (u∘A) f V ∧ EqOn (f∘R) u V:=by
  intro V r A₀ c a fs bound geometry
  have positive (d:ℝ)(D:d₀<d)(y:Y):
      ∃s>0,HasDerivAt (fun t=>t-f (d,c d y t)) s (f (d,y)):=by
    let fd:=fun z:Y=>f (d,z)
    have joined:ContMDiff I₂ K ∞ (fun z:Y=>(d,z)):=contMDiff_const.prodMk contMDiff_id
    have ft:ContMDiff I₂ RModel ∞ fd:=contMDiffOn_univ.mp
      (fs.comp joined.contMDiffOn (fun z _=>⟨D,mem_univ z⟩))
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
    have nt(θ:Y):a d θ≠1:=geometry d D θ
    exact c30rTod5_the_original_compact_connected_angle_fixes_the_contact_derivative_sign_from_its_actual_maximum_height
      fd ft.continuous (c d) hzero (a d) p₁.1 p₁.2 nt y
  refine c30rTod5_the_true_normalized_angular_contact_of_one_actual_stationary_height_makes_its_own_smooth_all_angle_alpha_recut
    d₀ f P Φ Ps Ws P₀ Pa W₀ Wa B B₀ fs bound ?_
  intro x X s S root
  let d:=x.1
  let t:=Real.exp d*s
  let θ:=P (-t) (Φ (x.2,-s))
  have D:d₀<d:=X.1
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
  obtain ⟨p,pp,pi⟩:=positive d D θ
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
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_timelike_fixed_alpha_lines_and_the_same_spacelike_stationary_graph_make_its_own_normalized_smooth_recut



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
theorem c30rTod5_the_same_genuine_extreme_end_and_its_actual_spacelike_section_produce_one_fixed_alpha_height_from_the_true_timelike_four_column
    (N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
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
    (Vtarget:(Ioi b×ˢ(univ:Set C))⊆k.target)
    (field:∀r∈Ioo (0:ℝ) δ,∀t:ℝ,∀y:C,∃ i:C,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
      H.g (X q) v v<0)
    (u:Q→ℝ)(B:ℝ)(B₀:0≤B):
    letI:=H.actualOrbitChartedSpace
    let V:Set (ℝ×C):=Ioi b×ˢuniv
    let G:=fun (r t:ℝ)(y:C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    let σ:=orientedStationaryTime up 1
    let U:=fun q:Q=>(N.product (u q,q)).val
    let r:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*u (k.symm z)
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    ContMDiffOn K CutModel ∞ k.symm k.target→ContMDiff CutModel RModel ∞ u→
    (∀z∈V,|r z.1*u (k.symm z)|≤B)→
    (∀z∈V,∀w:TangentSpace CutModel (k.symm z),
      let q:=k.symm z
      let v:=mfderiv CutModel STModel U q w
      0≤H.g (U q) v v) →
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
  have fs:ContMDiffOn K RModel ∞ f V:=contMDiffOn_const.mul (uS.comp_contMDiffOn (kS.mono Vtarget))
  have small(z:ℝ×C)(Z:z∈V):|r z.1*f z|≤B:=by
    change |r z.1*(σ*u (k.symm z))|≤B
    rw [mul_comm σ,←mul_assoc,abs_mul,sA,mul_one]
    exact size z Z
  refine c30rTod5_the_actual_timelike_fixed_alpha_lines_and_the_same_spacelike_stationary_graph_make_its_own_normalized_smooth_recut
    b f P Φ Ps Ws P₀ Pa Φ₀ Φa B B₀ fs small ?_
  intro d D y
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
  have hS:ContMDiff RModel RModel ∞ (fun t:ℝ=>h₀ (q t)):=contMDiff_const.mul (uS.comp qS)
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
      N T time k b δ bd up P J Γ Φ P₀ Pa invariant zero physical d D α t).2.2.1
  have Rpos:r d∈Ioo (0:ℝ) δ:=
    ⟨Real.exp_pos _,(Real.exp_lt_exp.mpr (neg_lt_neg D)).trans_le bd⟩
  obtain ⟨i,hi,m⟩:=field (r d) Rpos t₀ (Φ (α,-(r d*t₀)))
  have vel:=c30rTod5_the_unscaled_original_fixed_alpha_test_line_reads_the_actual_time_minus_radial_drift_column_at_every_true_time
    H.g J Γ Φ W Φ₀ Φa flowW i α (r d) t₀ hi m
  have neg:H.g (L t₀) (velocity L t₀) (velocity L t₀)<0:=by
    rw [evt]
    simpa only [LC,G] using vel.2.2.2
  have US:ContMDiff CutModel STModel ∞ U:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (N.productSmooth.comp (uS.prodMk contMDiff_id))
  let ZG:=fun t:ℝ=>(N.product (σ*h₀ (q t),q t)).val
  have Gsame:ZG=U∘q:=by
    funext t
    change (N.product (σ*(σ*u (q t)),q t)).val=(N.product (u (q t),q t)).val
    rw [←mul_assoc,ss,one_mul]
  have ok:0≤H.g (ZG t₀) (velocity ZG t₀) (velocity ZG t₀):=by
    rw [Gsame]
    let qv:TangentSpace CutModel (q t₀):=mfderiv RModel CutModel q t₀ (1:ℝ)
    have dv:velocity (U∘q) t₀=mfderiv CutModel STModel U (q t₀) qv:=by
      change mfderiv RModel STModel (U∘q) t₀ (1:ℝ)=_
      rw [mfderiv_comp t₀ (US.mdifferentiableAt (by simp)) qD] <;> rfl
    rw [dv]
    exact spacelike (Z t₀) (zV t₀) qv
  exact c30rTod5_the_actual_timelike_test_curve_cannot_have_unit_graph_height_slope_on_its_original_spacelike_section
    N H.g q h₀ σ t₀ (deriv (fun t=>h₀ (q t)) t₀) tContact dH qD neg ok

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_extreme_end_and_its_actual_spacelike_section_produce_one_fixed_alpha_height_from_the_true_timelike_four_column
