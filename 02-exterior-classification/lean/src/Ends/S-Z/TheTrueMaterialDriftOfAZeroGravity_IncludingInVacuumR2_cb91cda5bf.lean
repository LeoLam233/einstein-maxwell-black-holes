import C30RSeatEndsEveryHarmonicScalarOnTheActualCompactOriginalChargedHorizonHasZeroTrueAngularDerivativeAndIsConstantOnItsOwnConnectedMaterialLabelR3
import C30RSeatEndsTheGenuineMetricGradientDensityOfAScalarOnThePhysicalAngularZeroSectionHasTheSameDivergenceAsItsLiteralFourDimensionalGaussianWriterR2
import C30RSeatEndsTheNativeAngularLaplacianOfAMaterialDerivativeVanishesOnTheOriginalZeroSectionWhenItsOwnKillingFieldPreservesTheTrueLaplacianOfTheOriginalScalar
import C30RSeatEndsTheSameChargedHorizonEinsteinEquationWithTheVanishingActualShearGivesTheMaterialInvarianceOfTheTrueAngularLaplacianAndTheExactHamiltonianGradientR2
import C30RSeatEndsTheMaterialDerivativeOfTheSamePositiveDensityIsAGenuineSmoothScalarOnTheWholeOriginalAngularLabelWithItsLiteralReadingInEveryPhysicalRoomR2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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

private def trueHorizonDataRestrictedToItsInnerEquationRoom {U V:Set E}(A:ActualSmoothNHWrittenData U)(s:V⊆U):ActualSmoothNHWrittenData V:=
 ⟨A.ellV,A.h₁,A.h₂,A.a,A.b,A.c,A.ψ,A.ζ,A.ellC.mono s,A.h₁C.mono s,A.h₂C.mono s,A.aC.mono s,A.bC.mono s,A.cC.mono s,A.ψC.mono s,A.ζC.mono s,fun z hz=>A.positive z (s hz),fun z hz=>A.time z (s hz),fun z hz=>A.radial z (s hz)⟩

/-- Connectedness, harmonicity and an extremum of the *original* positive
density force WΓ=0 without division by F, even on a vacuum component. -/
theorem the_actual_material_Killing_drift_of_a_counted_degenerate_Einstein_Maxwell_end_preserves_its_own_genuine_positive_solenoidal_density_on_its_whole_compact_connected_angle
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ):
 let e:=fun i:C=>chartAt Y i
 let g:=fun i:C=>Γ ∘ (e i).symm
 ∀i y,y∈Metric.ball (e i i) (A i).d→fderiv ℝ (g i) y (chargedNativePhysicalDriftVector (A i).A (g i) y)=0:=by
 classical
 intro e g
 let O:=fun i:C=>Metric.ball (e i i) (A i).d
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 have tgt(i:C){y:Y}(hy:y∈O i):y∈(e i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C):ContDiffOn ℝ ∞ (g i) (O i):=by
   intro y hy
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((e i).open_target.mem_nhds (tgt i hy))))).contDiffWithinAt
 have vanish:=one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room A owns Γ gs gp pde
 obtain ⟨u,us,uread⟩:=one_native_positive_density_and_its_own_actual_material_drift_have_one_global_smooth_material_derivative_on_the_original_counted_angle A Γ gs
 let gu:=fun i:C=>u ∘ (e i).symm
 have harmonic(i:C)(y:Y)(hy:y∈O i):(∑k:Fin 2,fderiv ℝ (actualNativeHarmonicScalarFlux (A i).A (gu i) k) y (trueChargedAngularBasis k))=0:=by
   let R:=A i
   let V:=originalChargedGaussianWrittenRoom R.w (O i)
   let U:=originalChargedGaussianWrittenRoom R.δ R.O
   have op:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
   have sub:V⊆U:=by intro z hz;exact ⟨⟨(neg_le_neg R.width).trans_lt hz.1.1,hz.1.2.trans_le R.width⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall hz.2.2)⟩
   let B:=trueHorizonDataRestrictedToItsInnerEquationRoom R.A sub
   have proj:MapsTo P V (O i):=fun z hz=>hz.2.2
   have axis:MapsTo L (O i) V:=by
     intro t ht
     have coord:actualSingleNullCollarRead (L t)=(0,0,t):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
     change actualSingleNullCollarRead (L t)∈Ioo (-R.w) R.w×ˢ((univ:Set ℝ)×ˢO i)
     rw [coord];exact ⟨⟨neg_lt_zero.mpr R.positive.1,R.positive.1⟩,mem_univ _,ht⟩
   let f:=g i ∘ P
   let p:=fun k=>D k f
   let w:=fun k (z:E)=>p k z+f z*actualNHScreenOneForm B.h₁ B.h₂ k z
   let v:=originalNHNativeRaised B w
   let h:=fun k l (z:E)=>actualNHScreenInverse B.a B.b B.c z k l
   let WΓ:=fun z=>v 0 z*p 0 z+v 1 z*p 1 z
   have em(z:E)(hz:z∈V):EinsteinMaxwellAt B.metric B.field z:=(R.equation z hz).1
   obtain ⟨gr,trace⟩:=the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon B op Metric.isOpen_ball proj axis (owns i).2 (g i) (reg i) (pde i)
   have wz(t:Y)(ht:t∈O i):∀k l,originalNHNativeSymmetricDerivative B w k l (L t)=0:=(vanish i t ht).1
   have pw(k:Fin 2):ContDiffOn ℝ ∞ (p k) V:=actual_chartPartial_smoothCoefficients f V op gr (actualNHScreenIx k)
   have ws(k:Fin 2):ContDiffOn ℝ ∞ (w k) V:=(pw k).add (gr.mul (B.screen_h_smooth k))
   have vs(k:Fin 2):ContDiffOn ℝ ∞ (v k) V:=by
     change ContDiffOn ℝ ∞ (fun z=>∑l:Fin 2,h k l z*w l z) V
     simp only [Fin.sum_univ_two];exact ((B.screen_inverse_entries_smooth k 0).mul (ws 0)).add ((B.screen_inverse_entries_smooth k 1).mul (ws 1))
   have WGsm:ContDiffOn ℝ ∞ WΓ V:=((vs 0).mul (pw 0)).add ((vs 1).mul (pw 1))
   have law:=the_original_hamiltonian_gradient_and_the_original_Killing_derivative_of_the_angular_laplacian_follow_on_the_actual_zero_section_from_its_vanishing_two_physical_squares B op f gr (fun z _ _=>gp _) (fun z hz _=>(em z hz).1) (fun z hz _=>(em z hz).2.2) (fun z hz _=>(em z hz).2.1) (O i) Metric.isOpen_ball axis (fun z hz _=>trace z hz) wz (fun t ht=>(vanish i t ht).2)
   have full:=the_material_derivative_of_an_original_scalar_is_harmonic_on_the_actual_angular_zero_section_if_its_own_Laplacian_is_fixed_by_the_true_Killing_drift B op w ws f gr (O i) Metric.isOpen_ball axis wz (fun t ht=>(law t ht).1) y hy
   have read(t:Y)(ht:t∈O i):gu i t=WΓ (L t):=
      (uread i t ht).trans (differentiating_the_actual_angular_density_in_its_own_native_drift_is_the_literal_old_raised_covector_applied_to_that_same_density_on_the_zero_section B (O i) Metric.isOpen_ball (g i) (reg i) t ht)
   have restrict:=the_divergence_of_the_genuine_angular_gradient_density_can_be_read_from_any_smooth_original_gaussian_scalar_agreeing_on_that_same_zero_section B op (O i) Metric.isOpen_ball axis WΓ WGsm (gu i) read y hy
   exact restrict.trans full
 have zero:=any_smooth_scalar_with_vanishing_native_gradient_density_divergence_on_the_actual_compact_charged_horizon_has_zero_differential_in_all_its_original_angular_rooms A (fun i=>(owns i).1) u us harmonic
 have con:=an_actual_smooth_scalar_with_all_angular_derivatives_zero_has_one_value_on_its_original_connected_material_horizon A u us zero
 obtain ⟨z,_,max⟩:=isCompact_univ.exists_isMaxOn (s:=univ) (Set.univ_nonempty : (Set.univ:Set C).Nonempty) gs.continuous.continuousOn
 have maxu: IsLocalMax (g z) (e z z):=by
   filter_upwards [] with t
   change Γ ((e z).symm t)≤Γ ((e z).symm (e z z))
   rw [(e z).left_inv (mem_chart_source Y z)]
   exact max (mem_univ _)
 have z0:u z=0:=by
   have base:(e z z)∈O z:=Metric.mem_ball_self (A z).positive.2
   have ru:=uread z (e z z) base
   rw [(e z).left_inv (mem_chart_source Y z),maxu.fderiv_eq_zero] at ru
   exact ru
 intro i y hy
 exact (uread i y hy).symm.trans ((con ((e i).symm y) z).trans z0)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_material_Killing_drift_of_a_counted_degenerate_Einstein_Maxwell_end_preserves_its_own_genuine_positive_solenoidal_density_on_its_whole_compact_connected_angle
