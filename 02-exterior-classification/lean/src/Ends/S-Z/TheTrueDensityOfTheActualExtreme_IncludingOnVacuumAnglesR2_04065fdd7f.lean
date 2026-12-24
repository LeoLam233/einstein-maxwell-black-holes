import C30RSeatEndsTheTrueMaterialDriftOfAZeroGravityEinsteinMaxwellHorizonActuallyFixesItsOwnSolenoidalDensityEverywhereIncludingInVacuumR2
import C30RSeatEndsTheActualSmoothAngularDriftOnOneCompactPhysicalLabelHasAUniqueCompleteJointlySmoothFlowFromItsOwnLocalLaunchWindowsR3
open Set Function Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- The true smooth scalar, not just its derivative in a written component,
is unchanged along every actual material integral curve. -/
theorem the_same_compact_electrovac_horizon_density_is_constant_along_all_times_of_its_actual_material_flow
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (W:(y:C)→TangentSpace PC y)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈ball (chartAt Y i i) (A i).d→
   mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (c:ℝ→C)(ic:IsMIntegralCurve c W)(t u:ℝ): Γ (c t)=Γ (c u):=by
 have zero:=the_actual_material_Killing_drift_of_a_counted_degenerate_Einstein_Maxwell_end_preserves_its_own_genuine_positive_solenoidal_density_on_its_whole_compact_connected_angle A owns Γ gs gp pde
 have pt(x:C):mfderiv PC RModel Γ x (W x)=0:=by
   let e:=chartAt Y x
   let f:=Γ ∘ e.symm
   have sx:x∈e.source:=mem_chart_source _ _
   have tx:e x∈e.target:=e.map_source sx
   have hx:e x∈ball (e x) (A x).d:=mem_ball_self (A x).positive.2
   have es:ContMDiffAt PC PC ∞ e x:=(contMDiffOn_chart (I:=PC) (x:=x)).contMDiffAt (e.open_source.mem_nhds sx)
   have bs:ContMDiffAt PC PC ∞ e.symm (e x):=(contMDiffOn_chart_symm (I:=PC) (x:=x)).contMDiffAt (e.open_target.mem_nhds tx)
   have fs:ContMDiffAt PC RModel ∞ f (e x):=(gs _).comp _ bs
   have eq:f ∘ e=ᶠ[𝓝 x]Γ:=by filter_upwards [e.open_source.mem_nhds sx] with b hb;exact congrArg Γ (e.left_inv hb)
   have d:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=RModel) (g:=f) (f:=(e:C→Y)) x (fs.mdifferentiableAt (by simp)) (es.mdifferentiableAt (by simp)) (W x)
   rw [eq.mfderiv_eq,read x x sx hx] at d
   refine d.trans ?_
   rw [mfderiv_eq_fderiv]
   change fderiv ℝ (Γ ∘ (chartAt Y x).symm) (chartAt Y x x) (chargedNativePhysicalDriftVector (A x).A (Γ ∘ (chartAt Y x).symm) (chartAt Y x x)) = (0:ℝ)
   exact zero x (chartAt Y x x) hx
 have dz(s:ℝ):HasDerivAt (Γ ∘ c) 0 s:=by
   have d:=((gs (c s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (ic s)
   have h:=(hasMFDerivAt_iff_hasFDerivAt.mp d).hasDerivAt
   have h₁:((1:ℝ→L[ℝ]ℝ).smulRight (W (c s))) 1=W (c s):=show (1:ℝ) • W (c s)=_ from one_smul _ _
   change HasDerivAt (Γ ∘ c) (mfderiv PC RModel Γ (c s) (((1:ℝ→L[ℝ]ℝ).smulRight (W (c s))) 1)) s at h
   rw [h₁,pt] at h;exact h
 exact is_const_of_deriv_eq_zero (fun s=>(dz s).differentiableAt) (fun s=>(dz s).deriv) t u
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_compact_electrovac_horizon_density_is_constant_along_all_times_of_its_actual_material_flow
