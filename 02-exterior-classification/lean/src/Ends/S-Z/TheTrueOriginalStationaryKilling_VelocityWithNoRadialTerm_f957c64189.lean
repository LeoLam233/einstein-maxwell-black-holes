import C30RSeatEndsTheSmoothJointLocalMaterialExpressionOfTheTrueStationaryActionDifferentiatesToItsOwnSignedGeneratorAndReadsThePhysicalKillingVectorOnEveryActualEndEventR2
import C30RSeatEndsInEveryGenuineAngularReadOfOneGaussianArmItsOriginalContinuousStationaryTimeIsTheSmoothSignedBoostAndActualAngularActionOnBothNormalAxesR3
import C30RSeatEndsTheSameActualPeriodicGaussianMetricAndMaxwellRowsPayAllNormalTimeOrdersOfEveryPhysicalErnstCovectorAndItsThreeOriginalPrimitivesR2
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*} [TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- In the normalized, genuinely moving near-horizon material room the time
leg of the *original* generator is small, and there is no radial leg. Its
entire remaining velocity is the actual old angular action in the fixed
launch chart.  The parameter extends smoothly across zero in this formula;
no smooth choice of a representative of minus log of the dilation is used. -/
theorem the_actual_stationary_generator_on_each_true_dilated_corotating_extreme_room_is_the_signed_small_time_leg_and_the_unchanged_smooth_angular_generator
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(up:Bool)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀y,P (0,y)=y)(i:C)
 (Γ:C→ℝ)(Φ:C×ℝ→C)(invariant:∀s y,Γ (P (s,y))=Γ y)
 (comm:∀s t y,P (s,Φ (y,t))=Φ (P (s,y),t))
 (δ:ℝ)(motion:∀r∈Ioo (0:ℝ) δ,∀v s y,J r (v+s,P (s,y))=H.flow.eval (orientedStationaryTime up s) (J r (v,y))):
 let e:=chartAt Y i
 let β:=chargedGaussianAngleProjection
 let plane:=fun w:ℝ×Y=>e (P (orientedStationaryTime up w.1,e.symm w.2))
 let gen:=fun u:Y=>fderiv ℝ plane (0,u) (1,0)
 let T:=fun (ε:ℝ)(x:E)=>(ε * orientedStationaryTime up 1) • eAxis 0+(gen (β x)).1 • eAxis 2+(gen (β x)).2 • eAxis 3
 let W:=β ⁻¹' e.target
 ContDiffOn ℝ ∞ (fun w:ℝ×E=>T w.1 w.2) (univ ×ˢ W) ∧
 (∀ε x,T ε x-T 0 x=(ε * orientedStationaryTime up 1) • eAxis 0) ∧
 ∀ε>0,∀x∈W,let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε
 let r:=ε*(x 1)
 let y:=Φ (e.symm (β x),-Real.log r)
 Γ y*r∈Ioo (0:ℝ) δ→MDifferentiableAt STModel STModel X x→
 mfderiv STModel STModel X x (T ε x)=H.T (X x):=by
 intro e β plane gen T W
 have ts:ContDiff ℝ ∞ (orientedStationaryTime up):=by cases up <;> first | exact contDiff_id | exact contDiff_id.neg
 have time0:orientedStationaryTime up 0=0:=by cases up <;> simp [orientedStationaryTime]
 have dtime:HasDerivAt (orientedStationaryTime up) (orientedStationaryTime up 1) 0:=by
   cases up
   · change HasDerivAt (fun t:ℝ=> -t) (-1) 0;exact (hasDerivAt_id (0:ℝ)).neg
   · change HasDerivAt id (1:ℝ) 0;exact hasDerivAt_id (0:ℝ)
 have pAt(u:Y)(hu:u∈e.target):ContDiffAt ℝ ∞ plane (0,u):=by
   have ec:ContMDiffAt PC PC ∞ e.symm u:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds hu)
   have sm:ContMDiffAt 𝓘(ℝ,ℝ×Y) PC ∞ (fun w:ℝ×Y=>P (orientedStationaryTime up w.1,e.symm w.2)) (0,u):=
     ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr (ts.comp contDiff_fst).contDiffAt).prodMk
       (ec.comp _ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)))
   have in':P (orientedStationaryTime up 0,e.symm u)∈e.source:=by rw [time0,p0];exact e.map_target hu
   have es:ContMDiffAt PC PC ∞ e (P (orientedStationaryTime up 0,e.symm u)):=
     (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds in')
   exact contMDiffAt_iff_contDiffAt.mp (es.comp (0,u) sm)
 have gs(u:Y)(hu:u∈e.target):ContDiffAt ℝ ∞ gen u:=((((pAt u hu).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp u
      (contDiffAt_const.prodMk contDiffAt_id))
 refine ⟨?_,?_,?_⟩
 · intro w hw
   have a:ContDiffAt ℝ ∞ (fun w:ℝ×E=>gen (β w.2)) w:=(gs _ hw.2).comp w (β.contDiff.comp contDiff_snd).contDiffAt
   exact (((contDiffAt_fst.mul contDiffAt_const).smul contDiffAt_const).add
     ((contDiffAt_fst.comp _ a).smul contDiffAt_const) |>.add ((contDiffAt_snd.comp _ a).smul contDiffAt_const)).contDiffWithinAt
 · intro ε x
   dsimp only [T];simp only [zero_mul,zero_smul,zero_add];abel
 · intro ε ep x hx X r y physical xs
   let z:=β x
   have at0:HasDerivAt (fun t:ℝ=>(t,z)) (1,0) 0:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
   have ang:HasDerivAt (fun t:ℝ=>plane (t,z)) (gen z) 0:=by
     have pg:HasFDerivAt plane (fderiv ℝ plane (0,z)) (0,z):=((pAt z hx).differentiableAt (by simp)).hasFDerivAt
     exact HasFDerivAt.comp_hasDerivAt (l:=plane) (f:=fun t:ℝ=>(t,z)) (0:ℝ) pg at0
   let a:=fun t:ℝ=>(x 0+ε*orientedStationaryTime up t) • eAxis 0 + (x 1) • eAxis 1 +
      (plane (t,z)).1 • eAxis 2 + (plane (t,z)).2 • eAxis 3
   have pa:plane (0,z)=z:=by change e (P (orientedStationaryTime up 0,e.symm z))=z;rw [time0,p0,e.right_inv hx]
   have az:a 0=x:=by
     change (x 0+ε*orientedStationaryTime up 0) • eAxis 0 + (x 1) • eAxis 1 + (plane (0,z)).1 • eAxis 2 + (plane (0,z)).2 • eAxis 3=x
     rw [pa,time0,mul_zero,add_zero]
     ext j;fin_cases j <;> simp [z,β,chargedGaussianAngleProjection,axisRead,eAxis]
   have ad:HasDerivAt a (T ε x) 0:=by
     have hs:=((((hasDerivAt_const (0:ℝ) (x 0)).add (dtime.const_mul ε)).smul_const (eAxis 0)).add (hasDerivAt_const (0:ℝ) ((x 1) • eAxis 1)))
     have da:HasDerivAt (fun t:ℝ=>(plane (t,z)).1) (gen z).1 0:=
       (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ang
     have db:HasDerivAt (fun t:ℝ=>(plane (t,z)).2) (gen z).2 0:=
       (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ang
     have h:=((hs.add (da.smul_const (eAxis 2))).add (db.smul_const (eAxis 3)))
     change HasDerivAt a (((0+ε*orientedStationaryTime up 1) • eAxis 0 + 0) + (gen z).1 • eAxis 2 + (gen z).2 • eAxis 3) 0 at h
     change HasDerivAt a ((ε*orientedStationaryTime up 1) • eAxis 0+(gen z).1 • eAxis 2+(gen z).2 • eAxis 3) 0
     simpa only [zero_add,add_zero] using h
   apply the_actual_differential_of_a_positive_material_writer_sends_the_exact_physical_stationary_motion_to_the_old_spacetime_generator H X x xs a (T ε x) az ad
   have near:∀ᶠ t:ℝ in 𝓝 0,P (orientedStationaryTime up t,e.symm z)∈e.source:=by
     have sm:ContinuousAt (fun t:ℝ=>P (orientedStationaryTime up t,e.symm z)) 0:=
       ps.continuous.continuousAt.comp (ts.continuous.continuousAt.prodMk continuousAt_const)
     exact sm (by change e.source∈𝓝 (P (orientedStationaryTime up 0,e.symm z));rw [time0,p0];exact e.open_source.mem_nhds (e.map_target hx))
   filter_upwards [near] with t ht
   have ar:(a t) 1=x 1:=by simp [a,eAxis]
   have av:(a t) 0=x 0+ε*orientedStationaryTime up t:=by simp [a,eAxis]
   have aa:β (a t)=plane (t,z):=by ext <;> simp [a,β,chargedGaussianAngleProjection,axisRead,eAxis]
   let g:=orientedStationaryTime up t
   have aa':e.symm (β (a t))=P (g,e.symm z):=by rw [aa];exact e.left_inv ht
   have tr:(x 0+ε*g)/ε-1/r=(x 0/ε-1/r)+g:=by field_simp [ep.ne'];ring
   have norm:(ε*((a t) 1))=r:=by rw [ar]
   change J (Γ (Φ (e.symm (β (a t)),-Real.log (ε*((a t) 1))))*(ε*((a t) 1)))
       (((a t) 0)/ε-1/(ε*((a t) 1)),Φ (e.symm (β (a t)),-Real.log (ε*((a t) 1))))=_
   rw [norm,aa',←comm g (-Real.log r) (e.symm z),invariant, av]
   change J (Γ y*r) ((x 0+ε*g)/ε-1/r,P (g,y))=_
   rw [tr,motion _ physical]
   have tt:orientedStationaryTime up g=t:=by cases up <;> simp [g,orientedStationaryTime]
   rw [tt];rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_stationary_generator_on_each_true_dilated_corotating_extreme_room_is_the_signed_small_time_leg_and_the_unchanged_smooth_angular_generator
