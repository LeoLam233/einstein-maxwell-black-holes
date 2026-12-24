import C30RSeatEndsTheTrueCompletedGaussianArmAndItsVerySameNormalExponentialGiveANegativePhysicalSquaredLengthForTheLogarithmicVelocityAtEveryNearbyPositivePointWithoutABoundOnItsOldCutHeightR2
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]

private theorem original_strip_tube {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (K:Set X)(kc:IsCompact K)(y:Y)(P:X×Y→Prop)
 (present:∀s∈K,∀ᶠ z:X×Y in 𝓝 (s,y),P z):∀ᶠ u:Y in 𝓝 y,∀s∈K,P (s,u):=by
 let B:Set (X×Y):={z|P z}
 have sub:K×ˢ({y}:Set Y)⊆interior B:=by
   rintro ⟨s,z⟩ ⟨hs,hz⟩;change z=y at hz;subst z;exact mem_interior_iff_mem_nhds.mpr (present s hs)
 obtain ⟨U,V,_,vo,uk,vy,all⟩:=generalized_tube_lemma kc isCompact_singleton isOpen_interior sub
 filter_upwards [vo.mem_nhds (vy (mem_singleton y))] with u hu
 intro s hs;exact interior_subset (all ⟨uk hs,hu⟩)

/-- The controlling timelike column is the actual derivative of the
two opposite normal dilations IN THE SAME original spacetime writer.
Although the centre of the chart need not exist in the physical
spacetime, every positive member is evaluated in the physical metric.
The two angular scale factors need only be continuous at the marked
label, since the actual time derivative keeps that label fixed. -/
theorem the_actual_stationary_missing_arm_writer_has_a_regular_timelike_log_fibre_on_each_finite_time_strip_uniformly_over_a_single_positive_radial_angular_germ
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i)
 (a b:C→ℝ)(ac:ContinuousAt a i)(bc:ContinuousAt b i)(ap:0<a i)(bp:0<b i)(K:Set ℝ)(kc:IsCompact K):
 let I:=actualArmSpacetimeRead J κ i
 let X:=fun (r:ℝ)(y:C)(s:ℝ)=>nativeArmNormalCoord i ((r*(a y*Real.exp s),r*(b y*Real.exp (-s))),y)
 let Y:=fun (r:ℝ)(y:C)(s:ℝ)=>I (D.e (X r y s))
 ∀ᶠ z:ℝ×C in 𝓝 (0,i),0<z.1→∀t∈K,let c:=Y z.1 z.2
   c t∈H.outside ∧ ContMDiffAt RModel STModel ∞ c t ∧ H.g (c t) (velocity c t) (velocity c t)<0:=by
 intro I X Y
 let Z:=fun z:ℝ×(ℝ×C)=>X z.2.1 z.2.2 z.1
 let A:=fun z:ℝ×(ℝ×C)=>a z.2.2*Real.exp z.1
 let B:=fun z:ℝ×(ℝ×C)=>b z.2.2*Real.exp (-z.1)
 let V:=fun z:ℝ×(ℝ×C)=>A z • eAxis 0 - B z • eAxis 1
 let C₀:=fun z:ℝ×(ℝ×C)=>0<z.2.1→let c:=Y z.2.1 z.2.2
     c z.1∈H.outside ∧ ContMDiffAt RModel STModel ∞ c z.1 ∧ H.g (c z.1) (velocity c z.1) (velocity c z.1)<0
 have finite:∀s∈K,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (s,(0,i)),C₀ z:=by
   intro s _
   let u:ℝ×(ℝ×C):=(s,(0,i));let p:=nativeArmOriginalCenter i
   have a0:0<A u:=mul_pos ap (Real.exp_pos _)
   have b0:0<B u:=mul_pos bp (Real.exp_pos _)
   have ca:ContinuousAt A u:=(ac.comp (f:=fun z:ℝ×(ℝ×C)=>z.2.2) continuousAt_snd.snd).mul (Real.continuous_exp.continuousAt.comp (f:=Prod.fst) continuousAt_fst)
   have cb:ContinuousAt B u:=(bc.comp (f:=fun z:ℝ×(ℝ×C)=>z.2.2) continuousAt_snd.snd).mul (Real.continuous_exp.continuousAt.comp (f:=fun z:ℝ×(ℝ×C)=>-z.1) continuousAt_fst.neg)
   have cv:ContinuousAt V u:=(ca.smul continuousAt_const).sub (cb.smul continuousAt_const)
   let v:=fun z:ℝ×(ℝ×C)=>((z.2.1*A z,z.2.1*B z),z.2.2)
   have v0:v u=(0,i):=by simp [v,u]
   have vc:ContinuousAt v u:=((continuousAt_snd.fst.mul ca).prodMk (continuousAt_snd.fst.mul cb)).prodMk continuousAt_snd.snd
   have cz:ContinuousAt Z u:=by
     apply ContinuousAt.comp (g:=nativeArmNormalCoord i) (f:=v) _ vc
     rw [v0];exact nativeArmNormalCoord_continuousAt i _ (mem_chart_source Ω i)
   have z0:Z u=p:=by change nativeArmNormalCoord i (v u)=_;rw [v0];simp [nativeArmNormalCoord,p,nativeArmOriginalCenter]
   have base:D.e (Z u)∈D.O:=by rw [z0,D.base];exact D.center
   have zU:Z u∈D.U:=by rw [z0];exact D.zero
   have ec:ContinuousAt (fun z=>D.e (Z z)) u:=((D.regular.contDiffAt (D.U.isOpen.mem_nhds zU)).continuousAt).comp (f:=Z) cz
   have read:=the_same_completed_named_arm_writes_its_actual_negative_metric_price_on_every_nearby_positive_logarithmic_velocity_in_the_fixed_normal_exponential H J κ T i D (A u) (B u) a0 b0
   have ne:Tendsto (fun z=>(Z z,V z)) (𝓝 u) (𝓝 (p,V u)):=by simpa only [z0] using (cz.prodMk cv).tendsto
   filter_upwards [ne.eventually read,cz.eventually (D.U.isOpen.mem_nhds zU),ec.eventually (D.O.isOpen.mem_nhds base),
      ca.eventually (Ioi_mem_nhds a0),cb.eventually (Ioi_mem_nhds b0)] with z written short near az bz
   intro rp c
   let r:=z.2.1;let y:=z.2.2;let t:=z.1
   obtain ⟨x0,x1,_⟩:=nativeArmNormalCoord_values i (v z)
   have left:0<(Z z) 0:=x0.symm ▸ mul_pos rp az
   have right:0<(Z z) 1:=x1.symm ▸ mul_pos rp bz
   obtain ⟨out,price⟩:=written left right
   have qr:=(D.properties (Z z) short).2.1.mpr ⟨left,right⟩
   have ir:ContMDiffAt NativeSpaceTimeModel STModel ∞ I (D.e (Z z)):=(D.raw _ near qr.1 qr.2).1.1
   have er:ContDiffAt ℝ ∞ (D.e:E→E) (Z z):=D.regular.contDiffAt (D.U.isOpen.mem_nhds short)
   let α:=X r y
   have sm:ContDiff ℝ ∞ α:=by
     dsimp only [α,X,nativeArmNormalCoord]
     fun_prop
   have da:HasDerivAt (fun l:ℝ=>r*(a y*Real.exp l)) (r*A z) t:=((Real.hasDerivAt_exp t).const_mul (a y)).const_mul r
   have dm:HasDerivAt (fun l:ℝ=>Real.exp (-l)) (-Real.exp (-t)) t:=by
     simpa only [Function.comp_def,neg_mul,mul_neg,neg_one_mul,mul_one,id_eq] using (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id' t).neg)
   have db:HasDerivAt (fun l:ℝ=>r*(b y*Real.exp (-l))) (-(r*B z)) t:=by simpa only [B,mul_neg] using (dm.const_mul (b y)).const_mul r
   have dα:HasDerivAt α (r • V z) t:=by
     have dx:=(((da.smul_const (eAxis 0)).add (db.smul_const (eAxis 1))).add_const (((chartAt Ω i) y).1 • eAxis 2)).add_const (((chartAt Ω i) y).2 • eAxis 3)
     simpa only [α,X,nativeArmNormalCoord,V,Pi.add_apply,Pi.smul_apply,smul_sub,smul_add,smul_neg,smul_smul,neg_smul,sub_eq_add_neg] using dx
   let f:E→M:=I∘D.e
   have dh:MDifferentiableAt NativeSpaceTimeModel STModel I (D.e (Z z)):=ir.mdifferentiableAt (by simp)
   have de:MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel (D.e:E→E) (Z z):=mdifferentiableAt_iff_differentiableAt.mpr (er.differentiableAt (by simp))
   have dF:=dh.comp (Z z) de
   have dαm:MDifferentiableAt RModel NativeSpaceTimeModel α t:=mdifferentiableAt_iff_differentiableAt.mpr dα.differentiableAt
   let N:=mfderiv NativeSpaceTimeModel STModel I (D.e (Z z)) (fderiv ℝ (D.e:E→E) (Z z) (V z))
   have vv:velocity c t=r • N:=by
     change mfderiv RModel STModel (f∘α) t 1=_
     rw [mfderiv_comp t dF dαm]
     change (mfderiv NativeSpaceTimeModel STModel f (Z z)) (mfderiv RModel NativeSpaceTimeModel α t (1:ℝ))=_
     have deriv:mfderiv RModel NativeSpaceTimeModel α t (1:ℝ)=r • V z:=by
       rw [mfderiv_eq_fderiv,dα.hasFDerivAt.fderiv]
       change (1:ℝ) • (r • V z)=r • V z
       exact one_smul ℝ _
     let L:E→L[ℝ]SpaceTimeModel:=mfderiv NativeSpaceTimeModel STModel f (Z z)
     have step:L (V z)=N:=by
       change mfderiv NativeSpaceTimeModel STModel (I∘D.e) (Z z) (V z)=N
       rw [mfderiv_comp (Z z) dh de]
       let D₀:E→L[ℝ]SpaceTimeModel:=mfderiv NativeSpaceTimeModel STModel I (D.e (Z z))
       change D₀ (mfderiv NativeSpaceTimeModel NativeSpaceTimeModel (D.e:E→E) (Z z) (V z))=D₀ (fderiv ℝ (D.e:E→E) (Z z) (V z))
       exact congrArg D₀ (congrArg (fun a:E→L[ℝ]E=>a (V z)) (mfderiv_eq_fderiv (f:=(D.e:E→E))))
     change L (mfderiv RModel NativeSpaceTimeModel α t (1:ℝ))=r • N
     exact (congrArg L deriv).trans ((L.map_smul r (V z)).trans (congrArg (fun u:SpaceTimeModel=>r • u) step))
   have regular:ContMDiffAt RModel STModel ∞ c t:=(ir.comp (Z z) (contMDiffAt_iff_contDiffAt.mpr er)).comp t (contMDiffAt_iff_contDiffAt.mpr sm.contDiffAt)
   refine ⟨out,regular,?_⟩
   rw [vv]
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
   exact mul_neg_of_pos_of_neg rp (mul_neg_of_pos_of_neg rp price)
 filter_upwards [original_strip_tube K kc ((0:ℝ),i) C₀ finite] with z all
 intro rp t ht;exact all t ht rp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_stationary_missing_arm_writer_has_a_regular_timelike_log_fibre_on_each_finite_time_strip_uniformly_over_a_single_positive_radial_angular_germ
