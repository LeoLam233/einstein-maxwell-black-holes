import C30RSeatEndsTheOriginalSolenoidalDensityEquationOnTheActualAngularPlaneAlonePaysTheTrueSpacetimeTraceOfTheWeightedHorizonShearR4
import C30RSeatEndsTheOneIntrinsicHorizonFluxThatGluesInThePhysicalAngularAtlasIsExactlyTheCurrentInTheGenuineNonnegativeEinsteinMaxwellDivergenceR4
import C30RSeatEndsTheStrictPhysicalScreenMakesTheActualEinsteinMaxwellDivergenceNonnegativeAndItsZeroPreciselyKillsTheSameShearAndBothWeightedElectromagneticRowsR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]

/-- All five entries are computed from the very same spacetime coefficients;
the two normal directions have not been identified with additional angles. -/
structure ActualChargedHorizonScreenStokesData where
 current:E→Y
 shear:Fin 2→Fin 2→E→ℝ
 magnetic:E→Fin 2→ℝ
 trace:E→ℝ
 energy:E→ℝ

def actualOriginalEightFieldStokesData {U:Set E}(A:ActualSmoothNHWrittenData U)(Γ:E→ℝ):ActualChargedHorizonScreenStokesData:=
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 let E₂:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E₂ i j z
 let v:=originalNHNativeRaised A W
 let source:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let Q:=fun j (z:SpaceTimeModel)=>∑k:Fin 2,S j k z*v k z
 let Z:=fun i (z:SpaceTimeModel)=>ρ z*originalNHNativeRaised A Q i z-Δ z*(ρ z*v i z)/2
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let u:=fun z=>Γ z*A.ψ z;let w:=fun z=>Γ z*β z
 let f:=fun z=>Γ z*source z
 let m₁:=fun z=>(2:ℝ)*u z*D 1 w z-f z*(ρ z*v 0 z)
 let m₀:=fun z=>(2:ℝ)*u z*D 0 w z+f z*(ρ z*v 1 z)
 let C₀:=fun z=>Z 0 z-m₁ z;let C₁:=fun z=>Z 1 z+m₀ z
 let B:=fun x=>(fun i=>D i w x)-u x • originalMaterialScreenStarLinear A.a A.b A.c x ((Γ x)⁻¹ • (fun i=>W i x))
 ⟨fun z=>(C₀ z,C₁ z),S,B,fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*S i j z,
 fun z=>(∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j z*S j k z*h k l z*S i l z)+2*(∑i:Fin 2,∑k:Fin 2,h i k z*B z i*B z k)⟩

def actualPhysicalAngularDensityCurrent {U:Set E}(A:ActualSmoothNHWrittenData U)(g:Y→ℝ)(k:Fin 2)(y:Y):ℝ:=
 let J:ActualChargedHorizonScreenStokesData:=actualOriginalEightFieldStokesData A (g ∘ chargedGaussianAngleProjection)
 if k=0 then (J.current (chargedGaussianAngleInjection y)).1 else (J.current (chargedGaussianAngleInjection y)).2

private def restrictData {U V:Set E}(A:ActualSmoothNHWrittenData U)(s:V⊆U):ActualSmoothNHWrittenData V:=
 ⟨A.ellV,A.h₁,A.h₂,A.a,A.b,A.c,A.ψ,A.ζ,A.ellC.mono s,A.h₁C.mono s,A.h₂C.mono s,A.aC.mono s,A.bC.mono s,A.cC.mono s,A.ψC.mono s,A.ζC.mono s,fun z hz=>A.positive z (s hz),fun z hz=>A.time z (s hz),fun z hz=>A.radial z (s hz)⟩

/-- The divergence of the actual coordinate pair is nonnegative, and equality
kills the shear and the two Maxwell defect rows, on exactly the ball where
the genuine Gaussian Einstein and Maxwell equations have been proved. -/
theorem one_true_counted_degenerate_horizon_room_pays_its_local_regular_flux_its_identification_with_the_actual_vector_and_the_exact_zero_shear_and_Maxwell_equality_case
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}{i:C}(R:OriginalNativeChargedHorizonRoom H j i)
 (read:originalNativeHorizonRoomReadsOnePhysicalPositiveScreen R)(ind:originalHorizonDataDependOnTheSameActualAngularPlane R.A)
 (g:Y→ℝ):
 let O:=Metric.ball (chartAt Y i i) R.d
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 let Γ:=g ∘ P
 let data:=actualOriginalEightFieldStokesData R.A Γ
 let ρ:=actualNHScreenDensity R.A.a R.A.b R.A.c
 let J:=actualPhysicalAngularDensityCurrent R.A g
 let divJ:=fun y=>∑k:Fin 2,fderiv ℝ (J k) y (trueChargedAngularBasis k)
 (ContDiffOn ℝ ∞ g O)→(∀y∈O,0<g y)→
 (∀y∈O,(∑k:Fin 2,fderiv ℝ (trueNativeGenuineHorizonAngularMassFlux R.A g k) y (trueChargedAngularBasis k))=0)→
 (∀k,ContDiffOn ℝ ∞ (J k) O) ∧
 (∀y∈O,ρ (L y) • chargedNativeActualFluxVector R.A g y=(2*J 0 y,2*J 1 y)) ∧
 ∀y∈O,0≤divJ y ∧ (divJ y=0 ↔ (∀k l,data.shear k l (L y)=0) ∧ ∀k,data.magnetic (L y) k=0):=by
 intro O L P Γ data ρ J divJ gs gp zero
 let V:=originalChargedGaussianWrittenRoom R.w O
 let U:=originalChargedGaussianWrittenRoom R.δ R.O
 have op:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 have sub:V⊆U:=by
   intro z hz
   exact ⟨⟨(neg_le_neg R.width).trans_lt hz.1.1,hz.1.2.trans_le R.width⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall hz.2.2)⟩
 let A:=restrictData R.A sub
 have proj:MapsTo P V O:=fun z hz=>hz.2.2
 have back(y:Y):P (L y)=y:=by ext <;> simp [P,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have axis:MapsTo L O V:=by
   intro y hy
   have coord:actualSingleNullCollarRead (L y)=(0,0,y):=by ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   change actualSingleNullCollarRead (L y)∈Ioo (-R.w) R.w×ˢ((univ:Set ℝ)×ˢO)
   rw [coord]
   exact ⟨⟨neg_lt_zero.mpr R.positive.1,R.positive.1⟩,mem_univ _,hy⟩
 have p:∀z∈V,axisRead 1 z=0→0<Γ z:=fun z hz _=>gp _ (proj hz)
 have em(z:E)(hz:z∈V):EinsteinMaxwellAt A.metric A.field z:=(R.equation z hz).1
 have ein(z:E)(hz:z∈V)(_ax:axisRead 1 z=0):∀k l,ricci A.metric z k l=2*emStress A.metric A.field z k l:=(em z hz).1
 have mx(z:E)(hz:z∈V)(_ax:axisRead 1 z=0):∀b d e,exteriorDerivative (hodgeTwo A.metric A.field) z b d e=0:=(em z hz).2.2
 obtain ⟨greg,trace⟩:=the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon A op Metric.isOpen_ball proj axis ind g gs zero
 have src:=the_two_genuine_source_currents_of_the_same_original_charged_horizon_make_a_single_smooth_angular_flux_whose_divergence_equals_the_sum_of_both_measured_squares A op Γ greg p ein mx (fun z hz _=>trace z hz)
 change ContDiffOn ℝ ∞ (fun z=>(data.current z).1) V ∧ ContDiffOn ℝ ∞ (fun z=>(data.current z).2) V ∧
    ∀z∈V,axisRead 1 z=0→ originalNHNativeAngularDerivative 0 (fun t=>(data.current t).1) z+originalNHNativeAngularDerivative 1 (fun t=>(data.current t).2) z=ρ z*data.energy z at src
 have reg(k:Fin 2):ContDiffOn ℝ ∞ (J k) O:=by
   fin_cases k
   · exact src.1.comp L.contDiff.contDiffOn axis
   · exact src.2.1.comp L.contDiff.contDiffOn axis
 have ax(y:Y):axisRead 1 (L y)=0:=by simp [L,chargedGaussianAngleInjection,axisRead,eAxis]
 have gEq:Γ ∘ L=g:=funext fun z=>congrArg g (back z)
 refine ⟨reg,?_,?_⟩
 · intro y hy
   have same:=the_density_times_the_actual_covariant_angular_flux_in_the_physical_atlas_has_precisely_the_two_written_components_of_the_original_positive_divergence A op y (axis hy) (ein _ (axis hy) (ax y)) (mx _ (axis hy) (ax y)) Γ greg (trace _ (axis hy))
   change ρ (L y) • chargedNativeActualFluxVector R.A (Γ ∘ L) y=(2*J 0 y,2*J 1 y) at same
   rw [gEq] at same
   exact same
 · intro y hy
   let x:=L y
   have hx:x∈V:=axis hy
   have a:0<ρ x:=Real.sqrt_pos.mpr (A.positive x hx)
   have p₀:=the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative (fun z=>(data.current z).1) y ((src.1.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)) 0
   have p₁:=the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative (fun z=>(data.current z).2) y ((src.2.1.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)) 1
   have div:divJ y=ρ x*data.energy x:=by
     change (∑k:Fin 2,fderiv ℝ (J k) y (trueChargedAngularBasis k))=_
     rw [Fin.sum_univ_two]
     exact (congrArg₂ (·+·) p₀ p₁).trans (src.2.2 x hx (ax y))
   have ca:0<A.a x:=(read.2.2.2.2.2 x (sub hx)).1
   have sy:data.shear 1 0 x=data.shear 0 1 x:=by
     change (_+_)/2=(_+_)/2
     rw [add_comm]
   have sq:=the_true_positive_angular_screen_turns_its_original_charged_divergence_energy_into_a_strict_sum_of_squares_for_the_same_shear_and_material_Maxwell_defect A x hx ca (fun k l=>data.shear k l x) (data.magnetic x) sy
   change 0≤data.energy x ∧ (data.energy x=0↔_) at sq
   rw [div]
   exact ⟨mul_nonneg a.le sq.1,(mul_eq_zero.trans (or_iff_right a.ne')).trans sq.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_true_counted_degenerate_horizon_room_pays_its_local_regular_flux_its_identification_with_the_actual_vector_and_the_exact_zero_shear_and_Maxwell_equality_case
