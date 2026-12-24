import C30RSeatEndsTheSmoothJointLocalMaterialExpressionOfTheTrueStationaryActionDifferentiatesToItsOwnSignedGeneratorAndReadsThePhysicalKillingVectorOnEveryActualEndEventR2
import C30RSeatEndsInEveryGenuineAngularReadOfOneGaussianArmItsOriginalContinuousStationaryTimeIsTheSmoothSignedBoostAndActualAngularActionOnBothNormalAxesR3
import C30RSeatEndsTheSameActualPeriodicGaussianMetricAndMaxwellRowsPayAllNormalTimeOrdersOfEveryPhysicalErnstCovectorAndItsThreeOriginalPrimitivesR2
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

/-- The time and angular coordinates are those of the same Gaussian writer.
The signed continuation of the stationary vector is independent of both
the radial and affine parameters; on the genuine side its image is the original T. -/
theorem the_actual_gaussian_stationary_vector_on_the_same_material_reading_has_every_signed_time_flat_order_before_any_field_or_potential_limit
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(up:Bool)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀y,P (0,y)=y)(i:C):
 let e:=chartAt Y i
 let β:E→L[ℝ]Y:=(axisRead 2).prod (axisRead 3)
 let plane:=fun w:ℝ×Y=>e (P (orientedStationaryTime up w.1,e.symm w.2))
 let gen:=fun u:Y=>fderiv ℝ plane (0,u) (1,0)
 let T₀:=fun u:Y=>orientedStationaryTime up 1 • eAxis 0+(gen u).1 • eAxis 2+(gen u).2 • eAxis 3
 let T:=T₀∘β
 let X:=fun z:E=>J (z 1) (z 0,e.symm (β z))
 let W:=β ⁻¹' e.target
 ContDiffOn ℝ ∞ T W ∧ (∀n j,gncActualTimeFlatOrder W n (fun z=>T z j)) ∧
 ∀x∈W,MDifferentiableAt STModel STModel X x→
 (∀s,J (x 1) (x 0+s,P (s,e.symm (β x)))=H.flow.eval (orientedStationaryTime up s) (X x))→
 mfderiv STModel STModel X x (T x)=H.T (X x):=by
 intro e β plane gen T₀ T X W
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
 have Ksm(u:Y)(hu:u∈e.target):ContDiffAt ℝ ∞ T₀ u:=by
   have gs:ContDiffAt ℝ ∞ gen u:=((((pAt u hu).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp u
      (contDiffAt_const.prodMk contDiffAt_id))
   exact (contDiffAt_const.add ((contDiffAt_fst.comp _ gs).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ gs).smul contDiffAt_const)
 have smooth:ContDiffOn ℝ ∞ T W:=fun z hz=>((Ksm (β z) hz).comp z β.contDiff.contDiffAt).contDiffWithinAt
 have wo:IsOpen W:=e.open_target.preimage β.continuous
 have β0:β (eAxis 0)=0:=by ext <;> simp [β,axisRead,eAxis]
 refine ⟨smooth,?_,?_⟩
 · intro n j
   refine ⟨(axisRead j).contDiff.comp_contDiffOn smooth,gnc_actual_real_sheet_filtration_preserved_by_open_germ _ (fun _=>0) W wo ?_ n (gnc_actual_real_sheet_zero_has_every_order W n)⟩
   intro z hz
   let l:=fderiv ℝ ((axisRead j)∘T₀) (β z)
   have der:HasFDerivAt ((axisRead j)∘T₀) l (β z):=
     (((axisRead j).contDiff.contDiffAt.comp _ (Ksm (β z) hz)).differentiableAt (by simp)).hasFDerivAt
   have d:=der.comp z β.hasFDerivAt
   change fderiv ℝ (((axisRead j)∘T₀)∘β) z (eAxis 0)=0
   rw [d.fderiv];change l (β (eAxis 0))=0;rw [β0,map_zero]
 · intro x hx xs motion
   let z:=β x
   have at0:HasDerivAt (fun t:ℝ=>(t,z)) (1,0) 0:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
   have ang:HasDerivAt (fun t:ℝ=>plane (t,z)) (gen z) 0:=by
     have pg:HasFDerivAt plane (fderiv ℝ plane (0,z)) (0,z):=((pAt z hx).differentiableAt (by simp)).hasFDerivAt
     exact HasFDerivAt.comp_hasDerivAt (l:=plane) (f:=fun t:ℝ=>(t,z)) (0:ℝ) pg at0
   let a:=fun t:ℝ=>(x 0+orientedStationaryTime up t) • eAxis 0 + (x 1) • eAxis 1 +
      (plane (t,z)).1 • eAxis 2 + (plane (t,z)).2 • eAxis 3
   have pa:plane (0,z)=z:=by change e (P (orientedStationaryTime up 0,e.symm z))=z;rw [time0,p0,e.right_inv hx]
   have az:a 0=x:=by
     change (x 0+orientedStationaryTime up 0) • eAxis 0 + (x 1) • eAxis 1 + (plane (0,z)).1 • eAxis 2 + (plane (0,z)).2 • eAxis 3=x
     rw [pa,time0,add_zero]
     ext j;fin_cases j <;> simp [z,β,axisRead,eAxis]
   have ad:HasDerivAt a (T x) 0:=by
     have hs:=((((hasDerivAt_const (0:ℝ) (x 0)).add dtime).smul_const (eAxis 0)).add (hasDerivAt_const (0:ℝ) ((x 1) • eAxis 1)))
     have da:HasDerivAt (fun t:ℝ=>(plane (t,z)).1) (gen z).1 0:=
       (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ang
     have db:HasDerivAt (fun t:ℝ=>(plane (t,z)).2) (gen z).2 0:=
       (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ang
     have h:=((hs.add (da.smul_const (eAxis 2))).add (db.smul_const (eAxis 3)))
     change HasDerivAt a (((0+orientedStationaryTime up 1) • eAxis 0 + 0) + (gen z).1 • eAxis 2 + (gen z).2 • eAxis 3) 0 at h
     change HasDerivAt a (orientedStationaryTime up 1 • eAxis 0+(gen z).1 • eAxis 2+(gen z).2 • eAxis 3) 0
     simpa only [zero_add,add_zero] using h
   apply the_actual_differential_of_a_positive_material_writer_sends_the_exact_physical_stationary_motion_to_the_old_spacetime_generator H X x xs a (T x) az ad
   have near:∀ᶠ t:ℝ in 𝓝 0,P (orientedStationaryTime up t,e.symm z)∈e.source:=by
     have sm:ContinuousAt (fun t:ℝ=>P (orientedStationaryTime up t,e.symm z)) 0:=
       ps.continuous.continuousAt.comp (ts.continuous.continuousAt.prodMk continuousAt_const)
     exact sm (by change e.source∈𝓝 (P (orientedStationaryTime up 0,e.symm z));rw [time0,p0];exact e.open_source.mem_nhds (e.map_target hx))
   filter_upwards [near] with t ht
   have ar:(a t) 1=x 1:=by simp [a,eAxis]
   have av:(a t) 0=x 0+orientedStationaryTime up t:=by simp [a,eAxis]
   have aa:β (a t)=plane (t,z):=by ext <;> simp [a,β,axisRead,eAxis]
   change J ((a t) 1) ((a t) 0,e.symm (β (a t)))=_
   rw [ar,av,aa];change J (x 1) (x 0+orientedStationaryTime up t,e.symm (e (P (orientedStationaryTime up t,e.symm z))))=_
   rw [e.left_inv ht,motion]
   have tt:orientedStationaryTime up (orientedStationaryTime up t)=t:=by cases up <;> simp [orientedStationaryTime]
   rw [tt]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_gaussian_stationary_vector_on_the_same_material_reading_has_every_signed_time_flat_order_before_any_field_or_potential_limit
