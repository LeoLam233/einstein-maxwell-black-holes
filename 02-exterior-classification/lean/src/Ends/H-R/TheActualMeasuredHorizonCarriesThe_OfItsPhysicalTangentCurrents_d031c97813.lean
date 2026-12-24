import C30RSeatEndsTheRealEightChargedHorizonFieldsGenerateTheirOwnFinitePositiveAngularMeasureOnExactlyTheirSmallPhysicalGaussianRoomsR3
import C30RSeatEndsThePhysicalAngularEinsteinMaxwellCurrentOfTheCountedZeroGravityGaussianDescendsToOneTangentVectorOnItsActualCompactLabel
import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3
import C30RSeatEndsTrueNonnegativeHorizonDivergencesVanishOnEveryOriginalMarkedChartFromTheirCommonVectorWithoutAssumingTheirScalarEnergiesWereAlreadyGluedR4
open Set Function Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "EC" => 𝓘(ℝ,LabelPlane)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

/-- Compact Stokes for the very current built from the charged Gaussian:
the two supplied components are on the original angular balls and no independent
area, reference manifold, sum rule, or flux-patching datum is supplied. -/
theorem the_intrinsic_native_metric_density_of_the_same_actual_counted_horizon_applies_compact_Stokes_to_an_arbitrary_single_physical_tangent_current
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (X:(z:C)→TangentSpace PC z)(J:C→Fin 2→Y→ℝ):
 let c:=fun i:C=>chartAt Y i
 let O:=fun i:C=>Metric.ball (c i i) (A i).d
 let ρ:=fun i y=>actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (chargedGaussianAngleInjection y)
 let divJ:=fun i y=>∑k:Fin 2,fderiv ℝ (J i k) y (trueChargedAngularBasis k)
 (∀i k,ContDiffOn ℝ ∞ (J i k) (O i))→
 (∀i x,x∈(c i).source→(c i) x∈O i→ρ i ((c i) x) • (mfderiv PC PC (c i) x) (X x)=(J i 0 ((c i) x),J i 1 ((c i) x)))→
 (∀i y,y∈O i→0≤divJ i y)→∀i y,y∈O i→divJ i y=0:=by
 classical
 intro c O ρ divJ reg component pos
 let F:=c30rTod5SamePhysicalProductAngles
 let K:=F.symm
 let e:=fun i:C=>c30rTod5PhysicalConvexAngularChart i ⟨O i,Metric.isOpen_ball⟩
 obtain ⟨B,chart,_,target,density,es,bs,μ,finite,meas⟩:=
   the_written_nonnegative_flux_of_one_genuine_charged_horizon_may_use_a_single_finite_measure_from_its_own_complete_family_of_original_screen_cells A
 letI:IsFiniteMeasure μ:=finite
 change B.chart=e at chart
 let JJ:=fun (i:C)(k:Fin 2)(z:LabelPlane)=>J i k (K z)
 let h:=fun (i:C)(z:LabelPlane)=>divJ i (K z)/B.realDensity i z
 let val:=fun (i x:C)=>h i ((e i) x)
 have area(i:C)(z:LabelPlane)(hz:z∈(e i).target):B.realDensity i z=ρ i (K z) ∧ 0<B.realDensity i z:=density i z hz
 have smooth(i:C)(k:Fin 2):ContDiffOn ℝ ∞ (JJ i k) (e i).target:=(reg i k).comp K.contDiff.contDiffOn (fun z hz=>(target i z).1 hz)
 have dcont(i:C):ContinuousOn (divJ i) (O i):=by
   intro z hz
   have d(k:Fin 2):ContDiffAt ℝ ∞ (fun y=>fderiv ℝ (J i k) y (trueChargedAngularBasis k)) z:=
     (((reg i k).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   simp only [divJ,Fin.sum_univ_two]
   exact ((d 0).add (d 1)).continuousAt.continuousWithinAt
 have hc(i:C):ContinuousOn (h i) (e i).target:=
   ((dcont i).comp K.continuous.continuousOn (fun z hz=>(target i z).1 hz)).div
     (by
       have db:ContinuousOn (B.realDensity i) (B.chart i).target:=B.densityContinuous i
       rw [chart] at db;exact db) (fun z hz=>(area i z hz).2.ne')
 have vcon(i:C):ContinuousOn (val i) (e i).source:=(hc i).comp (e i).continuousOn (fun z hz=>(e i).map_source hz)
 have dj(i:C)(z:LabelPlane)(hz:z∈(e i).target): (∑k:Fin 2,fderiv ℝ (JJ i k) z (labelAxis k))=divJ i (K z):=by
   apply Finset.sum_congr rfl
   intro k _
   have dy:=((reg i k).contDiffAt (Metric.isOpen_ball.mem_nhds ((target i z).1 hz))).differentiableAt (by simp)
   have line:=dy.hasFDerivAt.comp z K.hasFDerivAt
   have G:K (labelAxis k)=trueChargedAngularBasis k:=by fin_cases k <;> rfl
   change fderiv ℝ (J i k ∘ (K:LabelPlane→Y)) z (labelAxis k)=_
   rw [line.fderiv,ContinuousLinearMap.comp_apply]
   change fderiv ℝ (J i k) (K z) (K (labelAxis k))=_;rw [G]
 have frame(i x:C)(hx:x∈(e i).source):
    (∑k:Fin 2,JJ i k (e i x) • labelAxis k)=B.realDensity i (e i x) • mfderiv PC EC (e i) x (X x):=by
   let y:=c i x
   have hit:y∈O i:=hx.1.2
   have tar:K (e i x)=y:=F.symm_apply_apply _
   have ds:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds hx.1.1)).mdifferentiableAt (by simp)
   have fs:ContMDiff PC EC ∞ F:=contMDiff_iff_contDiff.mpr F.contDiff
   have chain:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=EC) (g:=(F:Y→LabelPlane)) (f:=((c i):C→Y)) x ((fs _).mdifferentiableAt (by simp)) ds (X x)
   rw [mfderiv_eq_fderiv,F.hasFDerivAt.fderiv] at chain
   change (mfderiv PC EC (e i) x) (X x)=F (_) at chain
   have scale:=congrArg F (component i x hx.1.1 hit)
   rw [map_smul] at scale
   have den: B.realDensity i (e i x)=ρ i y:=(area i _ ((e i).map_source hx)).1.trans (congrArg (ρ i) tar)
   have left:(∑k:Fin 2,JJ i k (e i x) • labelAxis k)=F (J i 0 y,J i 1 y):=by
     apply F.symm.injective
     rw [F.symm_apply_apply, map_sum]
     simp only [Fin.sum_univ_two, JJ, tar, map_smul]
     change J i 0 y • ((1,0):Y)+J i 1 y • ((0,1):Y)=(J i 0 y,J i 1 y)
     ext <;> simp
   rw [left,den,chain]
   exact scale.symm
 have abst:=every_nonnegative_written_charged_energy_of_the_same_physical_angular_current_vanishes_on_its_own_entire_chart_without_presuming_an_invariant_scalar_energy B μ
   (by simpa only [chart] using meas)
   (fun i z hz=>(area i z (by simpa only [chart] using hz)).2)
   (by simpa only [chart] using es) (by simpa only [chart] using bs)
   labelAxis JJ (fun i k=>by simpa only [chart] using (smooth i k).of_le (show (1:WithTop ℕ∞)≤∞ by simp))
   X (by
    intro i x hx
    have ce : B.chart i=e i:=congrFun chart i
    rw [ce] at hx ⊢
    exact frame i x hx) val (by simpa only [chart] using vcon)
   (fun i x hx=>by
    rw [chart] at hx
    exact div_nonneg (pos i _ ((target i _).1 ((e i).map_source hx))) (area i _ ((e i).map_source hx)).2.le)
   (fun i z hz=>by
     rw [chart] at hz ⊢
     rw [dj i z hz]
     change _=B.realDensity i z*(divJ i (K ((e i) ((e i).symm z)))/B.realDensity i ((e i) ((e i).symm z)))
     rw [(e i).right_inv hz];field_simp [(area i z hz).2.ne'])
 intro i y hy
 have z:(F y)∈(e i).target:=(target i _).2 (by change K (F y)∈O i;rw [show K (F y)=y from F.symm_apply_apply _];exact hy)
 have Xs:(e i).symm (F y)∈(B.chart i).source:=by rw [chart];exact (e i).map_target z
 have res:=abst i _ Xs
 change divJ i (K ((e i) ((e i).symm (F y))))/B.realDensity i ((e i) ((e i).symm (F y)))=0 at res
 rw [(e i).right_inv z,show K (F y)=y from F.symm_apply_apply _] at res
 exact (div_eq_zero_iff.mp res).resolve_right (area i _ z).2.ne'

def nativeMetricDensityGradient {O:Set E}(A:ActualSmoothNHWrittenData O)(g:Y→ℝ)(y:Y):Y:=
 chargedPhysicalPlaneSharp A (chargedGaussianAngleInjection y) (fderiv ℝ g y)

/-- The gradient of an arbitrary scalar uses the same inverse metric already
supplied by the counted charged horizon, via the metric dual of its actual
chart derivative. The construction works also at a zero of the scalar. -/
theorem every_actual_smooth_angular_scalar_has_one_intrinsic_gradient_with_the_true_reads_in_the_same_native_horizon_rooms
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (f:C→ℝ)(fs:ContMDiff PC RModel ∞ f):
 let c:=fun i:C=>chartAt Y i
 let g:=fun i:C=>f ∘ (c i).symm
 ∃X:(x:C)→TangentSpace PC x,∀i x,x∈(c i).source→(c i) x∈Metric.ball (c i i) (A i).d→
 (mfderiv PC PC (c i) x) (X x)=nativeMetricDensityGradient (A i).A (g i) ((c i) x):=by
 intro c g
 let v:=fun i:C=>nativeMetricDensityGradient (A i).A (g i)
 let X:=fun x:C=>mfderiv PC PC (c x).symm (c x x) (v x (c x x))
 have tgt(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):y∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have amem(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):
    chargedGaussianAngleInjection y∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have kk:actualSingleNullCollarRead (chargedGaussianAngleInjection y)=(0,0,y):=by ext <;> simp [chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   have pos:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,kk]
   exact ⟨⟨neg_lt_zero.mpr pos,pos⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall hy)⟩
 refine ⟨X,?_⟩
 intro i x src ball
 let e:=c x;let b:=c i;let z:=e x;let P:=chargedGaussianNativeAngularChange x i
 let L:=chargedGaussianAngleInjection
 have s:x∈e.source:=mem_chart_source _ _
 have y:e.symm z=x:=e.left_inv s
 have tar:z∈e.target:=e.map_source s
 have si:e.symm z∈b.source:=by rw [y];exact src
 have hit:z∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
 have atP:P z=b x:=congrArg (fun a:C=>b a) y
 have ht:P z∈Metric.ball (b i) (A i).d:=by rw [atP];exact ball
 have tr:=the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane x i z tar si
 have fields:=the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A x i z hit si ht
 simp only [chargedTrueAngularAxisPoint,zero_smul,zero_add] at fields
 have ds:MDifferentiableAt PC PC b (e.symm z):=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)).contMDiffAt (b.open_source.mem_nhds si)).mdifferentiableAt (by simp)
 have bs:MDifferentiableAt PC PC e.symm z:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=x)).contMDiffAt (e.open_target.mem_nhds tar)).mdifferentiableAt (by simp)
 have dg:DifferentiableAt ℝ (g i) (P z):=(contMDiffAt_iff_contDiffAt.mp ((fs _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (b.open_target.mem_nhds (tgt i ht))))).differentiableAt (by simp)
 have es:ContinuousAt e.symm z:=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds tar)
 have read:g x=ᶠ[𝓝 z](g i ∘ P):=by filter_upwards [es (b.open_source.mem_nhds si)] with t h;exact congrArg f (b.left_inv h).symm
 have pd:fderiv ℝ (g x) z=(fderiv ℝ (g i) (P z)).comp (fderiv ℝ P z):=(read.fderiv_eq (𝕜:=ℝ)).trans (dg.hasFDerivAt.comp z (tr.1.differentiableAt (by simp)).hasFDerivAt).fderiv
 have nat:fderiv ℝ P z (v x z)=v i (P z):=by
   apply (the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen (A i).A (L (P z)) (amem i ht) _ _).1
   intro t
   obtain ⟨p,hp⟩:=tr.2 t
   change fderiv ℝ P z p=t at hp
   rw [←hp]
   have chart:=fields.2.2.1 (v x z) p
   have srcGram:chargedTrueScreenG (A x).A (L z) (v x z) p=fderiv ℝ (g x) z p:=(the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen (A x).A (L z) (amem x hit) _ _).2 rfl p
   rw [pd] at srcGram
   exact chart.symm.trans srcGram
 have bridge:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(b:C→Y)) (f:=(e.symm:Y→C)) z ds bs (v x z)
 rw [mfderiv_eq_fderiv,y] at bridge
 rw [atP] at nat
 exact bridge.symm.trans nat

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_intrinsic_native_metric_density_of_the_same_actual_counted_horizon_applies_compact_Stokes_to_an_arbitrary_single_physical_tangent_current
#print axioms EMClassification.C30RSeatEnds.every_actual_smooth_angular_scalar_has_one_intrinsic_gradient_with_the_true_reads_in_the_same_native_horizon_rooms
