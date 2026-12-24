import C30RSeatEndsWhenTheActualStationaryMotionHasNoAngularVelocityTheGenuineGaussianScreenKillsBothOriginalKomarAndFaradayMixedNullRowsAndTheirTrueDualsR2
import C30RSeatEndsAnAllTimePhysicalNearHorizonEstimateForAnActualOriginalPotentialForcesItsTrueSheetTraceToBeAffineTimeIndependentAndStationaryAroundTheSamePhysicalAngle
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


/-- This works on the genuine physical angular body, chart by chart. The two
normal coordinates are frozen, and only the two actual transverse derivatives
in its own native four-dimensional chart have been set to zero. -/
theorem the_signed_two_plane_zero_rows_of_a_material_scalar_on_a_real_angular_disk_make_its_trace_constant_on_that_whole_disk
 (f:E→ℝ)(y:Ω)(a:ℝ)(ap:0<a)(O:Set E)(op:IsOpen O)(sm:ContDiffOn ℝ ∞ f O)
 (inc:MapsTo c30rTod5LiftArmScreen (Metric.ball y a) O)
 (zero:∀b∈Metric.ball y a,∀ j:Ix4,j=2∨j=3→chartPartial f (c30rTod5LiftArmScreen b) j=0):
 ∀b∈Metric.ball y a,f (c30rTod5LiftArmScreen b)=f (c30rTod5LiftArmScreen y):=by
 let η:Ω→L[ℝ]E:=(ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (eAxis 2))+
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (eAxis 3))
 have val(b:Ω):η b=c30rTod5LiftArmScreen b:=rfl
 let h:=f∘η
 have ds(x:Ω)(hx:x∈Metric.ball y a):HasFDerivAt h ((fderiv ℝ f (η x)).comp η) x:=
   ((sm.contDiffAt (op.mem_nhds (inc hx))).differentiableAt (by simp)).hasFDerivAt.comp x η.hasFDerivAt
 have dh(x:Ω)(hx:x∈Metric.ball y a):fderiv ℝ h x=0:=by
   rw [(ds x hx).fderiv]
   apply ContinuousLinearMap.ext
   intro w
   change (fderiv ℝ f (η x)) (w.1 • eAxis 2+w.2 • eAxis 3)=0
   rw [map_add,map_smul,map_smul,show fderiv ℝ f (η x) (eAxis 2)=0 from zero x hx 2 (Or.inl rfl),
      show fderiv ℝ f (η x) (eAxis 3)=0 from zero x hx 3 (Or.inr rfl),smul_zero,smul_zero,zero_add]
 intro b hb
 exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y a).isPreconnected
    (fun x hx=>(ds x hx).differentiableAt.differentiableWithinAt) (fun x hx=>dh x hx) hb (Metric.mem_ball_self ap)

theorem locally_constant_actual_readings_of_a_connected_physical_angular_trace_have_one_value_on_its_entire_original_body
 {C V:Type*}[TopologicalSpace C][PreconnectedSpace C](f:C→V)
 (localRead:∀i:C,∀ᶠ y in 𝓝 i,f y=f i):∀i j,f i=f j:=by
 have c:IsLocallyConstant f:=by
   intro U
   apply isOpen_iff_mem_nhds.mpr
   intro i hi
   filter_upwards [localRead i] with y hy
   change f y∈U;rw [hy];exact hi
 intro i j
 exact c.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ i) (mem_univ j)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_signed_two_plane_zero_rows_of_a_material_scalar_on_a_real_angular_disk_make_its_trace_constant_on_that_whole_disk
#print axioms EMClassification.C30RSeatEnds.locally_constant_actual_readings_of_a_connected_physical_angular_trace_have_one_value_on_its_entire_original_body
