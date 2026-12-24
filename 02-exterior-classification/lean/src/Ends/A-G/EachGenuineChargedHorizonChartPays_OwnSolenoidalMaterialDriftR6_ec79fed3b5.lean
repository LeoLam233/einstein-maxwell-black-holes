import C30RSeatEndsTheGenuineMaterialDriftOfTheOriginalChargedHorizonKillsItsActualElectricAndOrientedMagneticScalarsInEveryOneOfItsOwnGaussianRoomsR2
import C30RSeatEndsThePhysicalSolenoidalAngularMassCurrentAndItsTransportedMagneticScalarPayTheActualFaradayTwoFormVariationOnEveryMovingTangentPairR6
import C30RSeatEndsTheCompleteMaterialDriftFlowOfTheOriginalSolenoidalDensityPreservesItsVeryOwnPhysicalAngularMetricOnAllTangentPairsAtAllActualTimesR7
import C30RSeatEndsTheGenuineElectricPotentialAndAngularFaradayTwoFormGlueAcrossAllTheOriginalGaussianRoomsWithTheirLiteralReceivedTangentDeterminants
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]


def originalChargedRoomMagneticArea {U:Set E}(A:ActualSmoothNHWrittenData U)(y:Y):Y→L[ℝ]Y→L[ℝ]ℝ:=
 A.ζ (chargedGaussianAngleInjection y) • originalMaterialMagneticPlaneArea

theorem each_real_charged_gaussian_ball_has_the_electric_drift_equation_and_full_two_leg_oriented_magnetic_Killing_identity
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (i:C)(y:Y)(hy:y∈Metric.ball (chartAt Y i i) (A i).d):
 let B:=(A i).A;let g:=Γ ∘ (chartAt Y i).symm;let V:=chargedNativePhysicalDriftVector B g;let F:=originalChargedRoomMagneticArea B
 (ContDiffAt ℝ ∞ (B.ψ ∘ chargedGaussianAngleInjection) y ∧ fderiv ℝ (B.ψ ∘ chargedGaussianAngleInjection) y (V y)=0) ∧
 (DifferentiableAt ℝ V y ∧ DifferentiableAt ℝ F y ∧
 ∀u v:Y,fderiv ℝ F y (V y) u v+F y (fderiv ℝ V y u) v+F y u (fderiv ℝ V y v)=0):=by
 intro B g V F
 let R:=A i;let L:=chargedGaussianAngleInjection;let U:=originalChargedGaussianWrittenRoom R.δ R.O
 let ρ:=actualNHScreenDensity B.a B.b B.c ∘ L
 let β:=actualNHScreenPhysicalMagnetism B.a B.b B.c B.ζ ∘ L
 have op:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod R.op)).preimage actualSingleNullCollarRead.continuous
 have axis(z:Y)(h:z∈Metric.ball (chartAt Y i i) R.d):L z∈U:=by
   have coord:actualSingleNullCollarRead (L z)=(0,0,z):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   change actualSingleNullCollarRead (L z)∈Ioo (-R.δ) R.δ×ˢ((univ:Set ℝ)×ˢR.O)
   have pos:0<R.δ:=R.positive.1.trans_le R.width
   rw [coord];exact ⟨⟨neg_lt_zero.mpr pos,pos⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall h)⟩
 have z:=op.mem_nhds (axis y hy)
 have eψ:ContDiffAt ℝ ∞ (B.ψ ∘ L) y:=(B.ψC.contDiffAt z).comp y L.contDiff.contDiffAt
 have dr:DifferentiableAt ℝ ρ y:=((B.screen_volume_smooth.contDiffAt z).comp y L.contDiff.contDiffAt).differentiableAt (by simp)
 have db:DifferentiableAt ℝ β y:=((B.screen_magnetic_scalar_smooth.contDiffAt z).comp y L.contDiff.contDiffAt).differentiableAt (by simp)
 have dv:DifferentiableAt ℝ V y:=(each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i y hy).2.1.differentiableAt (by simp)
 have clean:=the_material_drift_of_a_true_original_electrovac_horizon_kills_both_of_its_local_physical_Maxwell_scalars_in_every_genuine_angular_room A owns Γ gs gp pde i y hy
 have mass:=pde i y hy
 simp only [Fin.sum_univ_two] at mass
 have lie:=the_actual_mass_divergence_and_drift_of_a_magnetic_scalar_pay_the_complete_two_column_Faraday_transport_equation ρ β V y dr db dv mass clean.2
 let U₂:=Metric.ball (chartAt Y i i) R.d
 let T:=fun t:Y=>(β t*ρ t) • originalMaterialMagneticPlaneArea
 have matchF:T=ᶠ[𝓝 y]F:=by
   filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht
   have rp:0<ρ t:=Real.sqrt_pos.mpr (B.positive (L t) (axis t ht))
   have mod:β t*ρ t=B.ζ (L t):=by change (B.ζ (L t)/ρ t)*ρ t=B.ζ (L t);exact div_mul_cancel₀ _ rp.ne'
   change (β t*ρ t) • originalMaterialMagneticPlaneArea=B.ζ (L t) • originalMaterialMagneticPlaneArea
   rw [mod]
 have T0:T y=F y:=matchF.self_of_nhds
 refine ⟨⟨eψ,clean.1⟩,dv,lie.1.congr_of_eventuallyEq matchF.symm,?_⟩
 intro u v
 rw [←matchF.fderiv_eq,←T0]
 exact lie.2 u v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_real_charged_gaussian_ball_has_the_electric_drift_equation_and_full_two_leg_oriented_magnetic_Killing_identity
