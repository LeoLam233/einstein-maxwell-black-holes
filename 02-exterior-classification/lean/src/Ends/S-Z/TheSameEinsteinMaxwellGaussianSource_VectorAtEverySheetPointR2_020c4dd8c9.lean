import C30RSeatEndsWhenTheActualStationaryMotionHasNoAngularVelocityTheGenuineGaussianScreenKillsBothOriginalKomarAndFaradayMixedNullRowsAndTheirTrueDualsR2
import C30RSeatEndsTheSameOriginalOrdinaryGaussianSectorPaysEveryPhysicalMatrixAndFaradayTimeJetNeededByTheThreeStationaryPotentialsWithoutAnUnpaidKomarOrMaxwellFlatnessAssumptionR2
namespace EMClassification.C30RSeatEnds
open ClassificationInput Set Filter Function Topology Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.ChartCovariance OriginalPotentialJets
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

/-- This is an assertion about the original signed electrovac Gaussian,
not free boundary or Maxwell data.  It holds for both choices of the
original orientation used on the real positive side. -/
theorem the_actual_original_gaussian_electrovac_equations_on_the_same_signed_room_force_the_normal_Komar_and_electromagnetic_rows_of_the_three_ADM_angular_differentials_to_vanish
 (H:ClassificationInput (M:=M) (S:=S))(X:ℝ×(ℝ×(ℝ×ℝ))→M)(κ P s δ:ℝ)(O:Set (ℝ×ℝ))
 (physical:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ P s δ O):
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 let W:=K⁻¹'(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let l:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2);let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let a:=fun z=>g z 3 3
 let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*l z) h₂ h₃ p q a
 ∀x∈W,axisRead 1 x=0→∀σ v A B:ℝ,let T:E→E:=fun _=>v • eAxis 0
   let c:=fun (Z:Cov2)(j:Ix4)=>chartB Z x (T x) (eAxis j)
   ∀j:Ix4,j=2 ∨ j=3→ c F j=0 ∧ c (writtenFixedHodge G F σ) j=0 ∧
    c (writtenFixedHodge G (writtenKillingTwo G T) σ) j-2*(A*c (writtenFixedHodge G F σ) j-B*c F j)=0:=by
 intro K Y W g F f l h₂ h₃ p q a G x hx zero σ v A B
 obtain ⟨tube,nrm,_,pure,_⟩:=physical
 obtain ⟨wo,_,_,_,_,_,_,skew,_,_⟩:=tube
 obtain ⟨lc,hc,kc,_,pd,_⟩:=nrm
 have dl:DifferentiableAt ℝ l x:=(lc.contDiffAt (wo.mem_nhds hx)).differentiableAt (by simp)
 have dh:DifferentiableAt ℝ h₂ x:=(hc.contDiffAt (wo.mem_nhds hx)).differentiableAt (by simp)
 have dk:DifferentiableAt ℝ h₃ x:=(kc.contDiffAt (wo.mem_nhds hx)).differentiableAt (by simp)
 have df:DifferentiableAt ℝ (fun z=> -2*κ+axisRead 1 z*l z) x:=
    (hasFDerivAt_const (-2*κ) x).differentiableAt.add ((axisRead 1).differentiableAt.mul dl)
 have za(i:Fin 2):F x 0 (gncOriginalScreenAxis i)=0:=by
    have re:=congrArg Complex.re ((pure x hx zero).1 i)
    simpa only [gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,zero_mul,mul_zero,sub_zero,add_zero] using re
 have sym(i j:Ix4):F x j i= -F x i j:=congrFun (congrFun (skew x) i) j
 exact (a_normal_to_the_original_gaussian_horizon_with_no_stationary_screen_velocity_pays_both_tangential_components_of_the_same_corrected_twist_and_Maxwell_differentials
   x zero _ h₂ h₃ p q a df dh dk (pd x hx).2 F sym (za 0) (za 1) σ v A B).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_gaussian_electrovac_equations_on_the_same_signed_room_force_the_normal_Komar_and_electromagnetic_rows_of_the_three_ADM_angular_differentials_to_vanish
