import C30RTod5TheSameMeasuredAnnularOpticalPressurePaysEveryInteriorDerivativeOfItsLiteralOriginalHarmonicRoof
import C30RTod5TheActualFinalOriginalHarmonicHeightKeepsItsOneLimitAndItsOwnFullTwoWrittenJetsR3
import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3
import C30RTod5TheSameFinalPhysicalContactGraphPaysItsOwnWeakJetsInTheOriginalUnitHarmonicMarkR4

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.RestNewton
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

/-- Read the true local all-orders pressure result at the original
same final graph and its fixed literal harmonic inverse.  The limiting
constant is an argument, the very one from the established exterior first
rate.  In the actual annular height it cancels identically. -/
theorem c30rTod5_the_same_final_original_harmonic_height_at_its_actual_limit_keeps_all_local_physical_annular_jets
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (u:Q→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let σ:=fun x=>f x/((1-f x)*Λ x)
    let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    ContMDiff CutModel RModel ∞ u→(∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ∀ vInf:ℝ,let v:=fun x=>u (k.symm x)-vInf
      RestActualExteriorFirstJetRate v (1/2:ℝ)→
      ∃ T≥1,∃ A≥1,∃ r>0,r≤1/8 ∧
        ∀K:Set SpaceModel,IsCompact K→K⊆Metric.ball 0 r→
          ∀n:ℕ,∃C≥0,∀x:SpaceModel,T<‖x‖→∀y∈K,
            ‖iteratedFDeriv ℝ n (fun z=>(A*‖x‖^(-(1/2):ℝ))⁻¹*
              restScaledAnnularCentered v x (‖x‖/4) z) y‖≤C:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro C Z ψ U f d Λ σ γ θ us law vInf v first
  let v₀:=u∘k.symm
  obtain ⟨R,R1,κ,kp,g,a,ss,t,ft⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors N mp
  obtain ⟨S,S1,vs,pde⟩:=
    c30rTod5_the_same_physical_uncut_zero_graph_satisfies_the_exact_stationary_density_equation_in_its_original_unit_harmonic_chart
      N Qe unit mp qa qb qψ k e b AF u gap us law
  let T:=max R S
  have T1:1≤T:=R1.trans (le_max_left _ _)
  have tR:restActualExteriorOpen T⊆restActualExteriorOpen R:=by
    intro x hx
    change T<‖x‖ at hx
    change R<‖x‖
    exact (le_max_left R S).trans_lt hx
  have tS:restActualExteriorOpen T⊆restActualExteriorOpen S:=by
    intro x hx
    change T<‖x‖ at hx
    change S<‖x‖
    exact (le_max_right R S).trans_lt hx
  obtain ⟨F,F1,A,A1,r,rp,rR,H⟩:=
    c30rTod5_the_same_physical_stationary_density_and_weak_height_pay_every_fixed_annular_jet_on_one_true_common_interior
      γ Λ σ v₀ θ vInf T κ T1 kp (fun i j=>⟨((g i j).1).mono tR,(g i j).2⟩)
      (a.1.mono tR) a.2 (ss.1.mono tR) ss.2
      (fun i=>⟨((t i).1).mono tR,(t i).2⟩)
      (fun x hx=>let z:=ft x (tR hx);⟨z.1,z.2.1,z.2.2.1,z.2.2.2.2⟩)
      (fun x hx=>vs x (tS hx)) first (fun x hx=>pde x (tS hx))
  refine ⟨F,F1,A,A1,r,rp,rR,fun K Kc Ks n=>?_⟩
  obtain ⟨B,B0,paid⟩:=H K Kc Ks n
  refine ⟨B,B0,fun x hx y hy=>?_⟩
  have same:restScaledAnnularCentered v x (‖x‖/4)=restScaledAnnularCentered v₀ x (‖x‖/4):=by
    funext q
    change (v₀ (restScaledAnnularMap x (‖x‖/4) q)-vInf)-(v₀ x-vInf)=v₀ (restScaledAnnularMap x (‖x‖/4) q)-v₀ x
    ring
  have written:(fun z=>(A*‖x‖^(-(1/2):ℝ))⁻¹*restScaledAnnularCentered v x (‖x‖/4) z)=
      (fun z=>(A*‖x‖^(-(1/2):ℝ))⁻¹*restScaledAnnularCentered v₀ x (‖x‖/4) z):=
    funext (fun z=>congrArg (fun t:ℝ=>(A*‖x‖^(-(1/2):ℝ))⁻¹*t) (congrFun same z))
  rw [written]
  exact paid x hx y hy

#print axioms c30rTod5_the_same_final_original_harmonic_height_at_its_actual_limit_keeps_all_local_physical_annular_jets
end
end EMClassification.Tod4
