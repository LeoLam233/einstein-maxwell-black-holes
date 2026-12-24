import integration_tod3.RestActualSameCutCyclicClosed
import integration_tod3.RestActualExteriorSphericalStokes
import integration_tod3.RestActualPhysicalErnstEndRead

/-! Apply exterior Stokes to the two exact closed Maxwell fields
on one chart and identify the C30R charge coefficient Qe-iQm.
The finite radius may be any outer physical sphere. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 SpinClifford Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_paired_spherical_density_is_normal_flux
    (B : Cov2) (τ σ r : ℝ) (n : GraphUnitSphere) :
    restActualPhysicalOrientedFarDensity B τ σ r n=
      actualMPNormalSphereRead (restActualCyclicCutCurrent B τ σ) 0 r n := by
  unfold restActualPhysicalOrientedFarDensity restActualWeightedOrientedCyclic actualMPNormalSphereRead
    restActualCyclicCutCurrent actualMPGreenSpherePoint restActualFarSpherePoint
  simp only [zero_add,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem rest_actual_same_physical_charge_integrable_on_every_far_sphere
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ R : ℝ)
    (tail : ∀ x : SpaceModel,R<‖x‖→ restTimeWrittenSlice τ x∈V)
    (m : Bool) (r : ℝ) (rR : R<r) (r0 : 0<r) :
    Integrable (restActualPhysicalOrientedFarDensity (C.twoForm m) τ C.orientation r)
      (volume : Measure SpaceModel).toSphere := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := restActualCyclicCutCurrent (C.twoForm m) τ C.orientation
  have jc (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen R) := fun x hx=>
    (rest_actual_same_cut_cyclic_current_C1 C m τ x (tail x hx) i).continuousAt.continuousWithinAt
  let h := fun n : GraphUnitSphere=>(r,n)
  have hc : Continuous h := continuous_const.prodMk continuous_id
  have hU : MapsTo h (univ : Set GraphUnitSphere) (Icc r r ×ˢ (univ : Set GraphUnitSphere)) :=
    fun _ _=>⟨⟨le_rfl,le_rfl⟩,mem_univ _⟩
  have U := (rest_actual_exterior_angular_density_continuous_annulus R r r rR r0 J jc).comp hc.continuousOn hU
  have V : Continuous (fun n=>actualMPNormalSphereRead J 0 r n) := continuousOn_univ.mp U
  have E : restActualPhysicalOrientedFarDensity (C.twoForm m) τ C.orientation r=
      (fun n=>actualMPNormalSphereRead J 0 r n) :=
    funext (rest_actual_paired_spherical_density_is_normal_flux (C.twoForm m) τ C.orientation r)
  rw [E]
  exact V.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

theorem rest_actual_same_closed_field_charge_constant_on_every_far_sphere
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ R : ℝ)
    (tail : ∀ x : SpaceModel,R<‖x‖→ restTimeWrittenSlice τ x∈V)
    (m : Bool) (a b : ℝ) (aR : R<a) (bR : R<b) (a0 : 0<a) (b0 : 0<b) :
    restActualPhysicalOrientedFarSphericalAverage (C.twoForm m) τ C.orientation a=
      restActualPhysicalOrientedFarSphericalAverage (C.twoForm m) τ C.orientation b := by
  let J := restActualCyclicCutCurrent (C.twoForm m) τ C.orientation
  have H := rest_actual_exterior_same_angular_flux_of_closed_current R a b J aR bR a0 b0
    (fun x hx i=>rest_actual_same_cut_cyclic_current_C1 C m τ x (tail x hx) i)
    (fun x hx=>rest_actual_same_cut_true_cyclic_divergence C m τ x (tail x hx))
  unfold restActualPhysicalOrientedFarSphericalAverage restActualSphereNormalizedAverage
  simp_rw [rest_actual_paired_spherical_density_is_normal_flux]
  exact congrArg (fun f : ℝ=>f/(4*Real.pi)) H

theorem rest_actual_same_Maxwell_charge_identifies_both_PhysicalMonopoles
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (r : ℝ) (rS : S<r) (r0 : 0<r) :
    let μ (m : Bool) := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ (.inr m)))
    restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation r=μ false ∧
    restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation r= -μ true := by
  have ξ : ∀ᶠ s : ℝ in atTop,S<s∧0<s := by
    filter_upwards [eventually_gt_atTop (max S 0)] with s hs
    exact ⟨(le_max_left _ _).trans_lt hs,(le_max_right _ _).trans_lt hs⟩
  have Int (m : Bool) : ∀ᶠ s in atTop,Integrable
      (restActualPhysicalOrientedFarDensity (C.twoForm m) τ C.orientation s) (volume : Measure SpaceModel).toSphere :=
    ξ.mono (fun s hs=>rest_actual_same_physical_charge_integrable_on_every_far_sphere C τ S tail m s hs.1 hs.2)
  have E := rest_actual_same_two_fields_oriented_far_sphere_flux_limits L tail (Int false) (Int true)
  have Cst (m : Bool) : Tendsto (fun s=>restActualPhysicalOrientedFarSphericalAverage (C.twoForm m) τ C.orientation s)
      atTop (𝓝 (restActualPhysicalOrientedFarSphericalAverage (C.twoForm m) τ C.orientation r)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ξ] with s hs
    exact rest_actual_same_closed_field_charge_constant_on_every_far_sphere C τ S tail m r s rS hs.1 r0 hs.2
  exact ⟨tendsto_nhds_unique (Cst true) E.1,tendsto_nhds_unique (Cst false) E.2⟩

theorem rest_actual_same_physical_Phi_has_original_complex_charge
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r)
    (a : ℝ) (aS : S<a) (a0 : 0<a) :
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
    Tendsto (fun r : ℝ=>(r:ℂ)*C.complexPotential (restTimeWrittenSlice τ (x r)))
      atTop (𝓝 ((Qe:ℂ)-Complex.I*(Qm:ℂ))) := by
  have E := (rest_actual_same_physical_Ernst_and_Phi_monopoles L Q tail x radius).2
  obtain ⟨P,P'⟩ := rest_actual_same_Maxwell_charge_identifies_both_PhysicalMonopoles L tail a aS a0
  dsimp only
  simpa only [P,P',Complex.ofReal_neg,mul_neg,sub_neg_eq_add] using E

#print axioms rest_actual_paired_spherical_density_is_normal_flux
#print axioms rest_actual_same_closed_field_charge_constant_on_every_far_sphere
#print axioms rest_actual_same_Maxwell_charge_identifies_both_PhysicalMonopoles
#print axioms rest_actual_same_physical_Phi_has_original_complex_charge
end
end EMClassification.Tod3.RestHarmonic
