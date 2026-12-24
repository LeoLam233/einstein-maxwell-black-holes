import C30RTod5TheSamePointwisePhysicalMaxwellRegistrationActuallyReadsOneOfTheTwoTrueWeightedOpticalModelsR2
import C30RTod5TheSameTrueOpticalSquareAndTheActualErnstMassSlotGiveTheirSharpOriginalWeightedDifferencesR2
import C30RTod5TheSameNativeHarmonicConormalGivesItsTrueWeightedShiftAndInverseLapseForBothPhysicalHandsR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "SV" => C30RTod5TrueWeightedVector

theorem c30rTod5_the_same_registered_physical_optical_graph_and_Maxwell_fields_pay_both_signed_original_infinity_errors_to_all_orders
    (h:SpatialCov2)(L:E→ℝ)(W:E→V3)(Er Φ:E→ℂ)(En Zn:E→V3)(R M ac jc:ℝ)(R1:1≤R)(Mp:0<M)
    (Legal:∀x:E,R<‖x‖→0<L x ∧ (∀i j,h x i j=h x j i) ∧
      ∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (Room:∀x:E,R<‖x‖→C30RTod5OriginalPhysicalMaxwellGraphPoint h L W Er Φ En Zn x)
    (Ens:∀i:Ix3,ContDiffOn ℝ ∞ (fun x=>En x i) (restActualExteriorOpen R))
    (Zns:∀i:Ix3,ContDiffOn ℝ ∞ (fun x=>Zn x i) (restActualExteriorOpen R))
    (Lsm:ContDiffOn ℝ ∞ L (restActualExteriorOpen R))
    (W2:SV R 2 1 W)
    (conf:∀i j,SS R 1 1 (fun x=>nativeSpinConformalMetric h L x i j-(1:SpinRealMatrix) i j)):
    let f:=fun x=>(actualWeakErnstP Er x).re
    let b:=fun x=> -(actualWeakErnstP Er x).im
    let p:=fun x=>(actualWeakErnstC Er Φ x).re
    let j:=fun x=>(actualWeakErnstC Er Φ x).im
    SS R 0 0 (fun x=>L x/‖x‖) →
    SS R 1 1 (fun x=>f x/‖x‖-M⁻¹) → SS R 0 1 b →
    SS R 1 1 (fun x=>p x-ac) → SS R 1 1 (fun x=>j x-jc) →
    (∀x:E,R<‖x‖→(L x)^2=f x^2+b x^2+p x^2+j x^2-1) →
    ∃ T≥R,1≤T ∧ ∀s:ℝ,SV T 2 2 (fun x=>En x-(s/2) • Zn x-
      actualNativeFrameD h (fun y=>Real.log (L y)) x):=by
  intro f b p j Ll ff bb pp jj square
  let m:=fun x=>f x+1-(p x^2+j x^2)/2
  let U:=nativeSpinConformalMetric h L
  let Z:=fun x=>(actualSpinFrame (h x)).transpose *ᵥ W x
  let w:=fun x=>(Real.sqrt (1+sq3 (Z x)))⁻¹
  let Y:=fun x=>w x • Z x
  let X:=fun x=>L x • Z x
  obtain ⟨Rcf,cfR,_,frame⟩:=
    c30rTod5_the_same_conformal_harmonic_Gram_pays_its_true_triangular_frame_and_dual_with_all_pure_order_zero_words U R R1 conf
  obtain ⟨Rm,mR,m1,mp,mi,p0,j0,br,defect⟩:=
    c30rTod5_the_same_optical_lapse_and_its_exact_original_two_ratio_squares_preserve_the_mass_and_lapse_defects_at_every_order
      L f b p j R M ac jc R1 Mp Ll ff bb pp jj (fun x hx=>⟨(Legal x hx).1,square x hx⟩)
  let J:=max Rcf Rm
  have cfJ:Rcf≤J:=le_max_left _ _
  have mJ:Rm≤J:=le_max_right _ _
  have RJ:R≤J:=cfR.trans cfJ
  have J1:1≤J:=R1.trans RJ
  have FJ(i j:Ix3):SS J 0 0 (fun x=>actualSpinFrame (U x) i j):=(frame i j).restrict cfJ
  have Z1:SV J 1 1 Z:=
    c30rTod5_the_same_conformal_dual_frame_raises_the_original_optical_travel_covector_with_exactly_its_native_weight
      h L W J J1 (Ll.restrict RJ) (fun i=>(W2 i).restrict RJ) (fun x hx=>Legal x (RJ.trans_lt hx)) FJ
  obtain ⟨T,TJ,T1,w0,w2,Y1,XM,sub⟩:=
    c30rTod5_the_actual_native_optical_travel_pays_both_signed_normalized_shifts_and_the_inverse_lapse_correction_at_every_word
      Z L m J J1 Z1 (Ll.restrict RJ) (mi.restrict mJ) (fun x hx=>mp x (mJ.trans_lt hx))
  have RT:R≤T:=RJ.trans TJ
  have mT:Rm≤T:=mJ.trans TJ
  let P:=fun x=>w x • c30rTod5TrueConformalNativeCovector h L f x
  let Q:=fun x=>(-w x) • c30rTod5TrueConformalNativeCovector h L b x
  let P₁:=fun x=>(-w x) • c30rTod5TrueConformalNativeCovector h L p x
  let Q₁:=fun x=>(-w x) • c30rTod5TrueConformalNativeCovector h L j x
  let g:=fun x=>actualNativeFrameD h (fun y=>Real.log (L y)) x
  let F:=fun (s:ℝ) x=>En x-(s/2) • Zn x-g x
  obtain ⟨pr,qr,p₁r,q₁r,pg,g0⟩:=
    c30rTod5_the_original_four_normalized_Maxwell_differentials_and_the_same_logarithmic_gradient_have_all_their_native_weights
      h L f b p j w T M⁻¹ ac jc T1 (ff.restrict RT) (bb.restrict RT)
      (pp.restrict RT) (jj.restrict RT) w0 w2 (defect.restrict mT)
      (Lsm.mono (fun _ hx=>RT.trans_lt hx)) (fun x hx=>Legal x (RT.trans_lt hx))
      (fun i j=>(FJ i j).restrict TJ)
  have smooth(s:ℝ)(i:Ix3):ContDiffOn ℝ ∞ (fun x=>F s x i) (restActualExteriorOpen T):=by
    have a:ContDiffOn ℝ ∞ (fun x=>En x i) (restActualExteriorOpen T):=(Ens i).mono (fun _ hx=>RT.trans_lt hx)
    have b:ContDiffOn ℝ ∞ (fun x=>Zn x i) (restActualExteriorOpen T):=(Zns i).mono (fun _ hx=>RT.trans_lt hx)
    exact (a.sub (contDiffOn_const.mul b)).sub (g0 i).1
  have sRead(x:E)(hx:T<‖x‖)(s:ℝ):
      F s x=c30rTod5PhysicalMaxwellSignedError (Y x) (P x) (Q x) (P₁ x) (Q₁ x) (X x) (g x) (p x) (j x) (b x) (m x) s ∨
      F s x=c30rTod5PhysicalMaxwellSignedError ((-1:ℝ) • Y x) (P x) (Q x) (P₁ x) (Q₁ x)
        ((-1:ℝ) • X x) (g x) (p x) (j x) (b x) (m x) s:=by
    obtain ⟨lp,sy,po⟩:=Legal x (RT.trans_lt hx)
    exact c30rTod5_the_actually_registered_point_of_the_original_Gauss_field_is_one_of_its_two_true_physical_Maxwell_models
      h L W Er Φ En Zn x lp sy po (Room x (RT.trans_lt hx)) (sub x hx).1 (sub x hx).2 s
  exact ⟨T,RT,T1,c30rTod5_the_same_globally_smooth_measured_Maxwell_error_gets_all_true_original_word_rates_from_its_two_actual_local_hands
    F Y P Q P₁ Q₁ X g p j b m T T1 Y1 pr qr p₁r q₁r pg (p0.restrict mT) (j0.restrict mT)
    (br.restrict mT) XM (fun x hx=>mp x (mT.trans_lt hx)) sub smooth sRead⟩

#print axioms c30rTod5_the_same_registered_physical_optical_graph_and_Maxwell_fields_pay_both_signed_original_infinity_errors_to_all_orders
end
end EMClassification.Tod4
