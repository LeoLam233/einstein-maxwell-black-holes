import C30RSeatEndsTheActualMaterialFlowOnItsOriginalChargedAngularPlanePreservesTheWeightedDivergenceIdentityAfterMultiplyingByAnySmoothTrueOrbitInvariantR3
import C30RSeatEndsTheActualCorotatingIsometryCarriesTheGenuineStationaryAngularGeneratorAndLeavesEveryErnstCoefficientOfItsTransformedPhysicalScreenUnchangedR4
import C30RSeatEndsTheSameEulerianPositiveAngularScreenAndItsPhysicalErnstDataGiveTheActualAreaMultiplierAndUnitNormalDensityForEveryCanonicalParameterR3
import C30RSeatEndsTheHorizonNormOfTheTrueAngularGeneratorIsNonnegativeAndSmoothInEveryNativeFrameOfItsOwnDegenerateSharpScreenR3
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

/-- The two weights are constructed, not assumed solenoidal. They are
respectively the sharp area ratio and the original horizontal unit-normal
density ratio, on this same physical Gaussian screen. -/
theorem the_same_stationary_physical_Ernst_trace_makes_the_actual_canonical_area_ratio_and_its_horizontal_unit_normal_weight_preserve_the_true_angular_mass_current
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀x,P (0,x)=x)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(fs:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
 (init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (read:∀i x:C,x∈(chartAt Ω i).source→chartAt Ω i x∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) x (W x)=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) (chartAt Ω i x))
 (comm:∀s t x,Φ (P (s,x),t)=P (s,Φ (x,t)))(inv:∀t x,Γ (Φ (x,t))=Γ x)
 (iso:∀t x u v,actualOriginalChargedTangentGram A (Φ (x,t)) (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedTangentGram A x u v)
 (pot:C→Ω₃)(pS:ContMDiff PC 𝓘(ℝ,Ω₃) ∞ pot)(pI:∀t x,pot (Φ (x,t))=pot x)
 (s:ℝ)(hs:s∈Icc (0:ℝ) 1)(i:C)(z:Ω)(live:z∈Metric.ball (chartAt Ω i i) (A i).d):
 let X:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>P (t,x)) 0 (1:ℝ)
 let q:=fun x:C=>actualOriginalChargedTangentGram A x (X x) (X x)
 let L:=fun x:C=>actualExtremeSharpCanonicalAngularWeight s (q x) (pot x).1 (pot x).2.1 (pot x).2.2
 let a:=fun x:C=>L x/(1+((1-s)/(1+s))*q x)
 let n:=fun x:C=>Real.sqrt (L x*Γ x)*a x
 let e:=chartAt Ω i
 let F:=trueNativeGenuineHorizonAngularMassFlux (A i).A (Γ∘e.symm)
 0<L (e.symm z) ∧ 0<1+((1-s)/(1+s))*q (e.symm z) ∧
 (∑k:Fin 2,fderiv ℝ (fun y=>a (e.symm y)*F k y) z (trueChargedAngularBasis k))=0 ∧
 (∑k:Fin 2,fderiv ℝ (fun y=>n (e.symm y)*F k y) z (trueChargedAngularBasis k))=0:=by
 intro X q L a n e F
 have invari:=the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen P Φ (actualOriginalChargedTangentGram A) ps fs p0 comm iso Γ pot inv pI
 have ai(t:ℝ)(x:C):a (Φ (x,t))=a x:=(invari.2.2 s t x).2.2
 have ni(t:ℝ)(x:C):n (Φ (x,t))=n x:=by
   have w:L (Φ (x,t))*Γ (Φ (x,t))=L x*Γ x:=(invari.2.2 s t x).2.1
   change Real.sqrt (L (Φ (x,t))*Γ (Φ (x,t)))*a (Φ (x,t))=Real.sqrt (L x*Γ x)*a x
   rw [w,ai]
 have rr:=the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame A owns Γ gs gp pde P ps p0 i z live
 have tar:z∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall live))
 have nat:ContMDiffAt PC PC ∞ e.symm z:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds tar)
 have pot':ContDiffAt ℝ ∞ (pot∘e.symm) z:=contMDiffAt_iff_contDiffAt.mp (pS.contMDiffAt.comp z nat)
 have gg:ContDiffAt ℝ ∞ (Γ∘e.symm) z:=contMDiffAt_iff_contDiffAt.mp (gs.contMDiffAt.comp z nat)
 have regular:=the_same_nonnegative_stationary_norm_and_original_three_angular_Ernst_fields_give_smooth_positive_true_area_and_horizontal_slice_density_multipliers
   s hs (q∘e.symm) (fun y=>(pot (e.symm y)).1) (fun y=>(pot (e.symm y)).2.1) (fun y=>(pot (e.symm y)).2.2) (Γ∘e.symm) z rr.2.2 (gp _) rr.2.1 pot'.fst pot'.snd.fst pot'.snd.snd gg
 have ac:ContDiffAt ℝ ∞ (a∘e.symm) z:=regular.2.2.2.1
 have nc:ContDiffAt ℝ ∞ (n∘e.symm) z:=regular.2.2.2.2
 exact ⟨regular.1,regular.2.1,
   multiplying_the_actual_physical_zero_gravity_horizon_mass_current_by_any_smooth_scalar_constant_on_its_actual_material_orbits_preserves_its_true_angular_divergence A owns Γ gs gp pde W Φ init curve read a ai i z live (ac.differentiableAt (by simp)),
   multiplying_the_actual_physical_zero_gravity_horizon_mass_current_by_any_smooth_scalar_constant_on_its_actual_material_orbits_preserves_its_true_angular_divergence A owns Γ gs gp pde W Φ init curve read n ni i z live (nc.differentiableAt (by simp))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_stationary_physical_Ernst_trace_makes_the_actual_canonical_area_ratio_and_its_horizontal_unit_normal_weight_preserve_the_true_angular_mass_current
