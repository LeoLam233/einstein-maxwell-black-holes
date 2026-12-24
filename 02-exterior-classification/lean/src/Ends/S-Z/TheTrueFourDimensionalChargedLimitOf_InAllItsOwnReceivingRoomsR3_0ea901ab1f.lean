import C30RSeatEndsTheSameActualChargedGaussianFaradayLimitIsTheElectricRadialWedgeAndTheOrientedMagneticAreaOnEachOriginalTangentPairR2
import C30RSeatEndsTheGenuineElectricPotentialAndAngularFaradayTwoFormGlueAcrossAllTheOriginalGaussianRoomsWithTheirLiteralReceivedTangentDeterminants
open Set Function Filter
open scoped ContDiff Topology Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "P" => actualNHSpacetimePhase Y
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- The two-form in physical Gaussian coordinates is intrinsic on the
angular tangent bundle, including the derivative of its electric scalar. -/
def genuineIntrinsicMaterialFaraday
 (Ψ:C→ℝ)(B:(y:C)→TangentSpace PC y→TangentSpace PC y→ℝ)(r:ℝ)(x:C)
 (a b:ℝ)(u:TangentSpace PC x)(p q:ℝ)(v:TangentSpace PC x):ℝ:=
 (Ψ x*b+r*(show ℝ from mfderiv PC RModel Ψ x u))*p-(Ψ x*q+r*(show ℝ from mfderiv PC RModel Ψ x v))*a+B x u v

theorem the_native_limiting_electric_scalar_is_smooth_on_its_actual_screen_and_its_full_Faraday_tensor_agrees_with_the_intrinsic_radial_electric_wedge_and_magnetic_area
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalHorizonDataDependOnTheSameActualAngularPlane (A i).A):
 let Ψ:=actualOriginalChargedElectricScalar A
 ContMDiff PC RModel ∞ Ψ ∧ ∀(i x:C),let e:=chartAt Y i
 x∈e.source→e x∈Metric.ball (e i) (A i).d→∀(t r a b:ℝ)(u:TangentSpace PC x)(p q:ℝ)(v:TangentSpace PC x),
 let L:=mfderiv PC PC e x
 chartB (A i).A.field (originalChargedNativePhaseVector (t,r,e x))
 (originalChargedNativePhaseVector (a,b,L u)) (originalChargedNativePhaseVector (p,q,L v))=
 genuineIntrinsicMaterialFaraday Ψ (actualOriginalChargedMagneticForm A) r x a b u p q v:=by
 intro Ψ
 have price(i x:C)(sx:x∈(chartAt Y i).source)(bx:chartAt Y i x∈Metric.ball (chartAt Y i i) (A i).d):
   let E₀:=chartAt Y i;let f:=(A i).A.ψ ∘ chargedGaussianAngleInjection
   ContDiffAt ℝ ∞ f (E₀ x) ∧ ContMDiffAt PC RModel ∞ Ψ x ∧
   ∀u:TangentSpace PC x,fderiv ℝ f (E₀ x) (mfderiv PC PC E₀ x u)=mfderiv PC RModel Ψ x u:=by
   intro E₀ f
   let B:=A i;let L:=chargedGaussianAngleInjection
   have dv:0<B.δ:=B.positive.1.trans_le B.width
   have yo:E₀ x∈B.O:=B.ball (Metric.ball_subset_closedBall bx)
   let U:=originalChargedGaussianWrittenRoom B.δ B.O
   have wo:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod B.op)).preimage actualSingleNullCollarRead.continuous
   have z:actualSingleNullCollarRead (L (E₀ x))=(0,0,E₀ x):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   have zv:L (E₀ x)∈U:=by
    change actualSingleNullCollarRead (L (E₀ x))∈Ioo (-B.δ) B.δ×ˢ((univ:Set ℝ)×ˢB.O)
    rw [z];exact ⟨⟨neg_lt_zero.mpr dv,dv⟩,mem_univ _,yo⟩
   have ff:ContDiffAt ℝ ∞ f (E₀ x):=(B.A.ψC.contDiffAt (wo.mem_nhds zv)).comp _ L.contDiff.contDiffAt
   have sm:ContMDiffAt PC PC ∞ E₀ x:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (E₀.open_source.mem_nhds sx)
   have mf:ContMDiffAt PC RModel ∞ f (E₀ x):=contMDiffAt_iff_contDiffAt.mpr ff
   have eq:(f ∘ E₀)=ᶠ[𝓝 x] Ψ:=by
    filter_upwards [E₀.open_source.mem_nhds sx,(E₀.continuousAt sx).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds bx)] with y hy h
    exact (each_genuine_original_charged_screen_chart_reads_one_global_electric_scalar_and_one_global_oriented_angular_faraday_form A i y hy h 0 0).1.symm
   refine ⟨ff,(mf.comp x sm).congr_of_eventuallyEq eq.symm,?_⟩
   intro u
   have raw:=DFunLike.congr_fun (eq.mfderiv_eq (I:=PC) (I':=RModel)) u
   rw [mfderiv_comp x (mf.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at raw
   exact raw
 constructor
 · intro x
   exact (price x x (mem_chart_source Y x) (Metric.mem_ball_self (A x).positive.2)).2.1
 · intro i x e sx bx t r a b u p q v L
   obtain ⟨ff,_,df⟩:=price i x sx bx
   obtain ⟨pot,mag⟩:=each_genuine_original_charged_screen_chart_reads_one_global_electric_scalar_and_one_global_oriented_angular_faraday_form A i x sx bx u v
   have leg:=the_same_actual_original_Faraday_limit_has_its_full_electric_radial_wedge_and_original_oriented_magnetic_area_on_every_physical_coordinate_column (A i).A (owns i) (t,r,e x) (a,b,L u) (p,q,L v) (ff.differentiableAt (by simp))
   change _=(((A i).A.ψ ∘ chargedGaussianAngleInjection) (e x)*b+r*fderiv ℝ ((A i).A.ψ ∘ chargedGaussianAngleInjection) (e x) (L u))*p-
     (((A i).A.ψ ∘ chargedGaussianAngleInjection) (e x)*q+r*fderiv ℝ ((A i).A.ψ ∘ chargedGaussianAngleInjection) (e x) (L v))*a+(A i).A.ζ (chargedGaussianAngleInjection (e x))*chargedTrueScreenArea (L u) (L v) at leg
   rw [leg]
   unfold genuineIntrinsicMaterialFaraday
   change _=(actualOriginalChargedElectricScalar A x*b+r*(show ℝ from mfderiv PC RModel Ψ x u))*p-(actualOriginalChargedElectricScalar A x*q+r*(show ℝ from mfderiv PC RModel Ψ x v))*a+actualOriginalChargedMagneticForm A x u v
   rw [mag,←df u,←df v,pot]
   rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_limiting_electric_scalar_is_smooth_on_its_actual_screen_and_its_full_Faraday_tensor_agrees_with_the_intrinsic_radial_electric_wedge_and_magnetic_area
