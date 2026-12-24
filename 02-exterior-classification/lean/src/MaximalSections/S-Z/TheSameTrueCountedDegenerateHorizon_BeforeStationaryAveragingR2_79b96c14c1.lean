import C30RTod5TheSameCountedChargedPhysicalHorizonProducesOneNonzeroSmoothAngularDensitySolvingAllItsActualNativeWeakTestsR3
import C30RTod5TheAbsoluteValueOfTheSameSignedChargedDensityObeysEveryTrueWeakTestOnItsOwnOriginalMeasuredAngleR2
import C30RTod5AContinuousDensityWithAllTheSameNativeWeakTestsIsAlreadyTheGenuineSmoothPhysicalScalarR3
import C30RTod5TheTrueTwoDimensionalAngularEquationReusesTheCertifiedLocalStrongMinimumWithoutAddingAnyPhysicalDirectionR4

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][ConnectedSpace Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- This is the strictly positive kernel on one unchanged actual Gaussian
angle, with no orbit action, spectral or a priori density assumption.
It is the literal regularized absolute value of the first signed kernel,
made smooth by its own weak tests, and then the local strong minimum
makes its zero set both open and closed on that same component. -/
theorem c30rTod5_the_same_actual_degenerate_screen_owns_its_everywhere_positive_smooth_solenoidal_density
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i)):
    ∃ Γ:Y→ℝ,ContMDiff I₂ I₁ ∞ Γ ∧ (∀y,0<Γ y) ∧ ActualOriginalScreenSolenoidalDensity A Γ := by
  classical
  obtain ⟨R,f,fs,fnz,fw⟩:=c30rTod5_the_original_charged_horizon_owns_one_nonzero_smooth_density_with_all_of_its_actual_adjoint_tests A B owns
  have fP:=c30rTod5_the_same_smooth_angular_density_with_all_native_weak_tests_is_solenoidal_in_every_original_gaussian_room A B R f fs fw
  let Γ:=fun x=>|f x|
  have w:∀i z (Z:z∈(B.B.chart i).target) (p:E₂→ℝ),ContDiff ℝ ∞ p→HasCompactSupport p→
      tsupport p⊆(R i z Z).O→
      (∫x,Γ x*(c30rTod5ActualCompactAngularAreaTest B.B i
        (c30rTod5EuclideanAngularWeakOperator (R i z Z).a (R i z Z).b p)) x ∂B.μ)=0:=
    fun i z Z p ps pc pt=>c30rTod5_the_absolute_value_of_one_same_charged_angular_density_satisfies_every_literal_original_weak_test
      A B owns f fs fP i z Z (R i z Z) p ps pc pt
  have gs:ContMDiff I₂ I₁ ∞ Γ:=
    c30rTod5_the_same_original_continuous_density_is_smooth_once_it_has_all_true_angular_adjoint_tests A B Γ fs.continuous.abs R w
  have gp:ActualOriginalScreenSolenoidalDensity A Γ:=
    c30rTod5_the_same_smooth_angular_density_with_all_native_weak_tests_is_solenoidal_in_every_original_gaussian_room A B R Γ gs w
  let Z:Set Y:={x|Γ x=0}
  have zc:IsClosed Z:=isClosed_eq gs.continuous continuous_const
  have zo:IsOpen Z:=by
    apply isOpen_iff_mem_nhds.mpr
    intro i I
    let e:=B.B.chart i
    have xi:i∈e.source:=B.B.centered i
    let z:=e i
    have zt:z∈e.target:=e.map_source xi
    let r:=R i z zt
    let g:=Γ∘e.symm
    have sx:ContDiffOn ℝ ∞ g e.target:=by
      intro t T
      exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp t
        ((B.inverse i).contMDiffAt (e.open_target.mem_nhds T)))).contDiffWithinAt
    have m:g z=0:=by
      change Γ (e.symm (e i))=0
      rw [e.left_inv xi]
      exact I
    let F:=c30rTod5WriteSameProductAngle
    let K:=c30rTod5ReadSameProductAngle
    have same:Γ∘(chartAt Ω i).symm=g∘F:=by
      funext a
      have read(v:E₂):e.symm v=(chartAt Ω i).symm (K v):=by
        change (B.B.chart i).symm v=_
        rw [B.chart i]
        rfl
      change Γ ((chartAt Ω i).symm a)=Γ (e.symm (F a))
      rw [read,c30rTod5_read_write_same_product_angle]
    have L0(t:E₂)(T:t∈r.O):c30rTod5ActualAngularNativeDivergenceOperator r.a r.b g t=0:=by
      let y:=K t
      have yb:y∈Metric.ball (chartAt Ω i i) (A i).d:=(B.target i t).1 (r.actual T)
      have read:F y=t:=c30rTod5_write_read_same_product_angle t
      have n:=c30rTod5_the_literal_native_weighted_angular_divergence_is_the_original_gaussian_mass_divergence
        (A i).A r.O r.O.isOpen g r.a r.b (fun k l=>(r.aS k l).contDiffOn) (fun k=>(r.bS k).contDiffOn)
        r.aRead r.bRead (sx.mono r.actual) y (read.symm ▸ T)
      have p:=gp i y yb
      rw [same] at p
      rw [read] at n
      exact n.symm.trans p
    have loc:=c30rTod5_a_true_nonnegative_two_dimensional_angular_density_reaching_zero_vanishes_in_its_own_germ
      r.O r.O.isOpen z r.contains r.a r.b g (fun k l=>(r.aS k l).contDiffOn) (fun k=>(r.bS k).contDiffOn)
      (sx.mono r.actual) (fun _ _=>abs_nonneg _) m r.c r.pc r.cOne r.ell L0
    have ep:ContinuousAt e i:=e.continuousOn.continuousAt (e.open_source.mem_nhds xi)
    filter_upwards [e.open_source.eventually_mem xi,(show ∀ᶠ x in 𝓝 i,g (e x)=0 from ep.eventually loc)] with x X h
    change g (e x)=0 at h
    change Γ (e.symm (e x))=0 at h
    rw [e.left_inv X] at h
    exact h
  refine ⟨Γ,gs,?_,gp⟩
  intro x
  by_contra bad
  have zero:Γ x=0:=le_antisymm (le_of_not_gt bad) (abs_nonneg _)
  have all:Z=univ:=IsClopen.eq_univ ⟨zc,zo⟩ ⟨x,zero⟩
  obtain ⟨y,h⟩:=fnz
  have yz:y∈Z:=all.symm ▸ mem_univ y
  exact h (abs_eq_zero.mp yz)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_degenerate_screen_owns_its_everywhere_positive_smooth_solenoidal_density