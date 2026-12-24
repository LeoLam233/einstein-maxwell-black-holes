import C30RTod5TheSameHarmonicErnstAndMaxwellPotentialsPayTheirTrueNormalizedReciprocalAndTwoRatioWordsR2
import C30RTod5TheSameOriginalHarmonicADMMassPaysItsTrueNormalizedOpticalRadiusAndItsOwnSmoothPositiveFloor
import _native_ldh_flux_15.C30RSeatFluxPhysicalInput

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.PairedGeometry Tod3.SwitchedFlux Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

theorem c30rTod5_the_same_bare_original_ADM_potentials_pay_their_full_true_unit_phase_rows_and_their_own_optical_square
    (D:RestActualOriginalPhysicalEndReceipt H τ)(mp:0<D.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1):
    let C:=D.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun x=>C.ernst ψ (Z x)
    let Φ:=fun x=>phase*C.complexPotential (Z x)
    let U:=actualWeakErnstU Er
    let Λ:=fun x=>Real.sqrt (-C.metric (Z x) 0 0/Complex.normSq (U x))
    let P:=fun x=>(actualWeakErnstP Er x).re
    let b:=fun x=> -(actualWeakErnstP Er x).im
    let a:=fun x=>(actualWeakErnstC Er Φ x).re
    let j:=fun x=>(actualWeakErnstC Er Φ x).im
    ∃ R≥max D.cutRadius D.productRadius,1≤R ∧ ∃ ac jc:ℝ,
      SS R 0 0 (fun x=>Λ x/‖x‖) ∧
      SS R 1 1 (fun x=>P x/‖x‖-D.sameADMMass⁻¹) ∧ SS R 0 1 b ∧
      SS R 1 1 (fun x=>a x-ac) ∧ SS R 1 1 (fun x=>j x-jc) ∧
      ContDiffOn ℝ ∞ Λ (restActualExteriorOpen R) ∧
      ∀x:E,R<‖x‖→U x≠0 ∧ 0<Λ x ∧ (Λ x)^2=P x^2+b x^2+a x^2+j x^2-1:=by
  intro C Z ψ Er Φ U Λ P b a j
  let r₀:=max D.cutRadius 0+1
  have rC:D.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rP:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  let qe:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation r₀
  let qm:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation r₀
  let Φ₀:=fun x=>C.complexPotential (Z x)
  let R₀:=max (max D.cutRadius D.productRadius) 1
  have R₁:1≤R₀:=le_max_right _ _
  have RP:D.productRadius≤R₀:=(le_max_right _ _).trans (le_max_left _ _)
  have B:=actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders H τ D r₀ rC rP
  have rooms:=actualOuter_bare_receipt_same_complex_U_and_Phi_are_smooth_on_the_original_end H τ D
  have Us:ContDiffOn ℝ ∞ U (restActualExteriorOpen R₀):=rooms.1.mono (fun _ hx=>RP.trans_lt hx)
  have Fs:ContDiffOn ℝ ∞ Φ₀ (restActualExteriorOpen R₀):=rooms.2.mono (fun _ hx=>RP.trans_lt hx)
  have pole (m:ℝ):ContDiffOn ℝ ∞ (restActualPureMonopole m) (restActualExteriorOpen R₀):=
    ((c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order R₀ R₁).scale m).1
  have weight:c30rTod5OriginalPowerLogWeight 1=actualOuterLogWeight:=funext (fun _=>pow_one _)
  have ur:SS R₀ 2 1 (fun x=>(U x).re-restActualPureMonopole D.sameADMMass x):=by
    refine ⟨(Complex.reCLM.contDiff.comp_contDiffOn Us).sub (pole _),?_⟩
    rw [weight]
    exact (actualOuter_same_remainder_log_rate_conversion _ 2).2 B.1
  have ui:SS R₀ 2 1 (fun x=>(U x).im):=by
    refine ⟨Complex.imCLM.contDiff.comp_contDiffOn Us,?_⟩
    rw [weight]
    exact (actualOuter_same_remainder_log_rate_conversion _ 2).2 B.2.1
  have fr:SS R₀ 2 1 (fun x=>(Φ₀ x).re-restActualPureMonopole qe x):=by
    refine ⟨(Complex.reCLM.contDiff.comp_contDiffOn Fs).sub (pole _),?_⟩
    rw [weight]
    exact (actualOuter_same_remainder_log_rate_conversion _ 2).2 B.2.2.1
  have fi:SS R₀ 2 1 (fun x=>(Φ₀ x).im-restActualPureMonopole (-qm) x):=by
    refine ⟨(Complex.imCLM.contDiff.comp_contDiffOn Fs).sub (pole _),?_⟩
    rw [weight]
    exact (actualOuter_same_remainder_log_rate_conversion _ 2).2 B.2.2.2
  let qre:=phase.re*qe-phase.im*(-qm)
  let qim:=phase.re*(-qm)+phase.im*qe
  have qr:SS R₀ 2 1 (fun x=>(Φ x).re-restActualPureMonopole qre x):=
    ((fr.scale phase.re).sub (fi.scale phase.im)).congr (fun x _=>by
      simp only [Φ,Φ₀,qre,Complex.mul_re,restActualPureMonopole];ring)
  have qi:SS R₀ 2 1 (fun x=>(Φ x).im-restActualPureMonopole qim x):=
    ((fi.scale phase.re).add (fr.scale phase.im)).congr (fun x _=>by
      simp only [Φ,Φ₀,qim,Complex.mul_im,restActualPureMonopole];ring)
  obtain ⟨R,R0,R1,nz,pR,bR,aR,jR⟩:=
    c30rTod5_the_same_true_mass_monopole_and_complex_charge_pay_the_literal_reciprocal_potential_and_both_native_Maxwell_ratios
      U Φ R₀ D.sameADMMass qre qim R₁ mp ur ui qr qi
  obtain ⟨L,L1,δ,δp,B₀,B0,ls,cs,fp,χ0,χ1⟩:=
    c30rTod5_the_original_ADM_mass_is_the_actual_leading_cylindrical_optical_radius_of_its_same_harmonic_chart D mp
  let T:=max R L
  have RT:R≤T:=le_max_left _ _
  have LT:L≤T:=le_max_right _ _
  let χ:=fun x:E=>‖x‖^2/(Λ x)^2
  have Bχ(x:E)(hx:T<‖x‖):0<Λ x ∧ δ≤χ x ∧ χ x≤B₀:=fp x (LT.trans_lt hx)
  have chi:SS T 0 0 χ:=C30RTod5TrueWeightedScalar.fromPure (cs.mono (fun _ hx=>LT.trans_lt hx)) χ0
  have sid:ContDiffOn ℝ ∞ (fun t:ℝ=>t) (Ioi (0:ℝ)):=contDiffOn_id
  have smooth:ContDiffOn ℝ ∞ (fun t:ℝ=>(Real.sqrt t)⁻¹) (Ioi (0:ℝ)):=
    (sid.sqrt (fun t ht=>(show 0<t from ht).ne')).inv
      (fun t ht=>(Real.sqrt_pos.mpr (show 0<t from ht)).ne')
  have l0:SS T 0 0 (fun x=>Λ x/‖x‖):=
    (chi.thenSmooth (R1.trans RT) δ B₀ δp B0 (fun x hx=>(Bχ x hx).2) _ smooth).congr
      (fun x hx=>by
        have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt (RT.trans_lt hx))
        have lp:0<Λ x:=(Bχ x hx).1
        change (Real.sqrt (‖x‖^2/(Λ x)^2))⁻¹=Λ x/‖x‖
        rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq rp.le,Real.sqrt_sq lp.le,inv_div])
  have sq_read(x:E)(hx:T<‖x‖):(Λ x)^2=P x^2+b x^2+a x^2+j x^2-1:=by
    let Cq:=C.toActualChargePhase phase unit
    have ec:(fun z=>Cq.ernst ψ (Z z))=Er:=funext (fun z=>
      (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C phase unit ψ (Z z)).2)
    have pc:(fun z=>Cq.complexPotential (Z z))=Φ:=funext (fun z=>
      (rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C phase unit ψ (Z z)).1)
    have orig:=actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse Cq ψ τ x
    try dsimp only at orig
    rw [ec,pc] at orig
    have id: P x^2+b x^2+a x^2+j x^2-1= -C.metric (Z x) 0 0/Complex.normSq (U x):=
      (orig (nz x (RT.trans_lt hx))).1
    change (Real.sqrt (-C.metric (Z x) 0 0/Complex.normSq (U x)))^2=_
    rw [Real.sq_sqrt (Real.sqrt_pos.mp (Bχ x hx).1).le,←id]
  exact ⟨T,((le_max_left _ _).trans R0).trans RT,R1.trans RT,qre/D.sameADMMass,qim/D.sameADMMass,
    l0,pR.restrict RT,bR.restrict RT,aR.restrict RT,jR.restrict RT,ls.mono (fun _ hx=>LT.trans_lt hx),
    fun x hx=>⟨nz x (RT.trans_lt hx),(Bχ x hx).1,sq_read x hx⟩⟩

#print axioms c30rTod5_the_same_bare_original_ADM_potentials_pay_their_full_true_unit_phase_rows_and_their_own_optical_square
end
end EMClassification.Tod4
