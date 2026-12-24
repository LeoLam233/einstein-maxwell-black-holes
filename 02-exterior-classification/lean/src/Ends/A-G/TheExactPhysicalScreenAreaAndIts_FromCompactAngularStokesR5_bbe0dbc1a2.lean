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
the two local components are on the original angular balls and no independent
area, reference manifold, sum rule, or flux-patching datum is supplied. -/
theorem the_actual_written_components_of_the_original_charged_current_cannot_have_positive_divergence_anywhere_on_its_real_compact_section
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(J:C→Fin 2→Y→ℝ):
 let c:=fun i:C=>chartAt Y i
 let O:=fun i:C=>Metric.ball (c i i) (A i).d
 let ρ:=fun i y=>actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (chargedGaussianAngleInjection y)
 let divJ:=fun i y=>∑k:Fin 2,fderiv ℝ (J i k) y (trueChargedAngularBasis k)
 (∀i k,ContDiffOn ℝ ∞ (J i k) (O i))→
 (∀i y,y∈O i→ρ i y • chargedNativeActualFluxVector (A i).A (Γ ∘ (c i).symm) y=(2*J i 0 y,2*J i 1 y))→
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
 obtain ⟨X,vec⟩:=one_actual_degenerate_horizon_and_one_smooth_angular_density_determine_an_intrinsic_flux_vector_on_its_own_label_with_the_correct_reading_through_every_native_tangent_map A Γ gs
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
 let Z:=fun x:C=>(1/2:ℝ) • X x
 have frame(i x:C)(hx:x∈(e i).source):
    (∑k:Fin 2,JJ i k (e i x) • labelAxis k)=B.realDensity i (e i x) • mfderiv PC EC (e i) x (Z x):=by
   let y:=c i x
   have hit:y∈O i:=hx.1.2
   have tar:K (e i x)=y:=F.symm_apply_apply _
   have raw:(mfderiv PC PC (c i) x) (X x)=chargedNativeActualFluxVector (A i).A (Γ ∘ (c i).symm) y:=vec i x hx.1.1 hit
   have ds:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds hx.1.1)).mdifferentiableAt (by simp)
   have fs:ContMDiff PC EC ∞ F:=contMDiff_iff_contDiff.mpr F.contDiff
   have chain:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=EC) (g:=(F:Y→LabelPlane)) (f:=((c i):C→Y)) x ((fs _).mdifferentiableAt (by simp)) ds (X x)
   rw [mfderiv_eq_fderiv,F.hasFDerivAt.fderiv,raw] at chain
   change (mfderiv PC EC (e i) x) (X x)=F (_) at chain
   have scale:=congrArg F (component i y hit)
   rw [map_smul] at scale
   have den: B.realDensity i (e i x)=ρ i y:=(area i _ ((e i).map_source hx)).1.trans (congrArg (ρ i) tar)
   have left:(∑k:Fin 2,JJ i k (e i x) • labelAxis k)=F (J i 0 y,J i 1 y):=by
     apply F.symm.injective
     rw [F.symm_apply_apply, map_sum]
     simp only [Fin.sum_univ_two, JJ, tar, map_smul]
     change J i 0 y • ((1,0):Y)+J i 1 y • ((0,1):Y)=(J i 0 y,J i 1 y)
     ext <;> simp
   rw [left,den];change _=ρ i y • (mfderiv PC EC (e i) x) ((1/2:ℝ) • X x)
   rw [map_smul,chain,smul_comm (ρ i y) (1/2:ℝ),scale]
   let pair:Y:=(J i 0 y,J i 1 y)
   have hh:(2*J i 0 y,2*J i 1 y)=(2:ℝ) • pair:=by ext <;> rfl
   have half: F pair=(1/2:ℝ) • (F (2*J i 0 y,2*J i 1 y):LabelPlane):=by
     rw [hh, map_smul, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul]
   exact half
 have abst:=every_nonnegative_written_charged_energy_of_the_same_physical_angular_current_vanishes_on_its_own_entire_chart_without_presuming_an_invariant_scalar_energy B μ
   (by simpa only [chart] using meas)
   (fun i z hz=>(area i z (by simpa only [chart] using hz)).2)
   (by simpa only [chart] using es) (by simpa only [chart] using bs)
   labelAxis JJ (fun i k=>by simpa only [chart] using (smooth i k).of_le (show (1:WithTop ℕ∞)≤∞ by simp))
   Z (by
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
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_written_components_of_the_original_charged_current_cannot_have_positive_divergence_anywhere_on_its_real_compact_section
