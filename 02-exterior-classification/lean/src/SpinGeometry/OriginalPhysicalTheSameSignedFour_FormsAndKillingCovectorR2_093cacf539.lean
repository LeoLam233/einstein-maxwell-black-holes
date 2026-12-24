import TOD2_FORWARD_KN_ACTUAL_BOTH_GENUINE_ORIGINAL_PROJECTIVE_FIELDS_AND_THE_UNINTEGRATED_DIRAC_CURRENTS_HAVE_LITERAL_CLOCK_FREE_READS_ON_EVERY_PAIR_H833E976EDB_M107
import _native_ldh_flux_15.C30RSeatFluxFacePhysicalElectric

/-! The signed finite room uses the same original metric, stationary
velocity, physical fields and Ernst scalars. Its clock-free tangential
rank gives both actual inward two-forms and the true Killing covector
smoothly on that room. In particular no smoothness of the two derived
Dirac forms is an additional interface at the finite face. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 Recovery SpinClifford SpinEnd
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

private theorem actual_finite_complex_division_smooth_from_its_nonzero_physical_divisor
    {O : Set SpaceModel} {f g : SpaceModel→ℂ}
    (fs : ContDiffOn ℝ ∞ f O) (gs : ContDiffOn ℝ ∞ g O) (gn : ∀y∈O,g y≠0) :
    ContDiffOn ℝ ∞ (fun y=>f y/g y) O := by
  simpa only [div_eq_mul_inv] using fs.mul (gs.fun_inv gn)

theorem the_original_signed_finite_fields_and_the_true_graph_jet_give_smooth_inward_form_and_covector_rows_in_their_own_room
    (O : Set SpaceModel)
    (B : SpaceModel→ChartBilinear) (T : SpaceModel→SpaceTimeModel)
    (J : SpaceModel→(SpaceModel→L[ℝ]SpaceTimeModel))
    (F : Ix4→SpaceModel→ChartBilinear) (U Φ : SpaceModel→ℂ)
    (Bs : ContDiffOn ℝ ∞ B O) (Ts : ContDiffOn ℝ ∞ T O)
    (Js : ContDiffOn ℝ ∞ J O) (Fs : ∀i,ContDiffOn ℝ ∞ (F i) O)
    (Us : ContDiffOn ℝ ∞ U O) (Φs : ContDiffOn ℝ ∞ Φ O)
    (Un : ∀y∈O,U y≠0) (qn : ∀y∈O,1+B y (T y) (T y)≠0)
    (alt : ∀y∈O,∀i a b,F i y a b= -F i y b a) :
    let q := fun y=>1+B y (T y) (T y)
    let L := fun y i=>knActualPhysicalClockFreeHorizontalFaceRank (B y) (T y) (J y (endUnitAxis i))
    let W := fun y i j=>∑ k : Ix4,
      actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U y) (Φ y) (q y) k*F k y (L y i) (L y j)
    let R := fun y i j=>trueFinitePairedElectricFormValue (U y) (Φ y) (q y) (fun k=>F k y) (L y i) (L y j)
    let b := fun y i=>B y (T y) (J y (endUnitAxis i))/q y
    (∀i j,ContDiffOn ℝ ∞ (fun y=>W y i j) O) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun y=>R y i j) O) ∧
    (∀i,ContDiffOn ℝ ∞ (fun y=>b y i) O) ∧
    ∀y∈O,∀i j,R y i j= -R y j i := by
  intro q L W R b
  have cJ (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>J y (endUnitAxis i)) O := Js.clm_apply contDiffOn_const
  have row (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>B y (T y) (J y (endUnitAxis i))) O :=
    (Bs.clm_apply Ts).clm_apply (cJ i)
  have qs : ContDiffOn ℝ ∞ q O := contDiffOn_const.add ((Bs.clm_apply Ts).clm_apply Ts)
  have bs (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>b y i) O := (row i).div qs qn
  have ls (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>L y i) O := by
    have eq (y : SpaceModel) : L y i=J y (endUnitAxis i)-(b y i) • T y := by
      simp [L,b,q,knActualPhysicalClockFreeHorizontalFaceRank,div_eq_mul_inv,sub_eq_add_neg,neg_smul,mul_comm]
    exact ((cJ i).sub ((bs i).smul Ts)).congr (fun y _=>eq y)
  have fs (k : Ix4) (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>F k y (L y i) (L y j)) O :=
    ((Fs k).clm_apply (ls i)).clm_apply (ls j)
  have usR : ContDiffOn ℝ ∞ (fun y=>(U y).re) O := Complex.reCLM.contDiff.comp_contDiffOn Us
  have usI : ContDiffOn ℝ ∞ (fun y=>(U y).im) O := Complex.imCLM.contDiff.comp_contDiffOn Us
  have normS : ContDiffOn ℝ ∞ (fun y=>Complex.normSq (U y)) O := by
    simp only [Complex.normSq_apply]
    exact (usR.mul usR).add (usI.mul usI)
  have uc : ContDiffOn ℝ ∞ (fun y=>star (U y)) O := Complex.conjCLE.contDiff.comp_contDiffOn Us
  have quot : ContDiffOn ℝ ∞ (fun y=>Φ y/U y) O := actual_finite_complex_division_smooth_from_its_nonzero_physical_divisor Φs Us Un
  have fStar : ContDiffOn ℝ ∞ (fun y=>star (Φ y/U y)) O := Complex.conjCLE.contDiff.comp_contDiffOn quot
  have asC : ContDiffOn ℝ ∞ (fun y=>((-(2*Complex.normSq (U y)/q y):ℝ):ℂ)) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (((contDiffOn_const.mul normS).div qs qn).neg)
  let μ := fun y=>(-star (U y))/(2*U y)
  have mS : ContDiffOn ℝ ∞ μ O :=
    actual_finite_complex_division_smooth_from_its_nonzero_physical_divisor uc.neg (contDiffOn_const.mul Us)
      (fun y hy=>mul_ne_zero (by norm_num) (Un y hy))
  have coeff₁ := (asC.mul fStar).mul uc
  have part₂ : ContDiffOn ℝ ∞ (fun y=>(1:ℂ)-star (Φ y/U y)*Φ y) O :=
    contDiffOn_const.sub (fStar.mul Φs)
  have coeff₂ := (asC.mul part₂).mul mS
  have cs (k : Ix4) :
      ContDiffOn ℝ ∞ (fun y=>actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients (U y) (Φ y) (q y) k) O := by
    fin_cases k
    · exact Complex.reCLM.contDiff.comp_contDiffOn coeff₁
    · exact (Complex.imCLM.contDiff.comp_contDiffOn coeff₁).neg
    · exact Complex.reCLM.contDiff.comp_contDiffOn coeff₂
    · exact (Complex.imCLM.contDiff.comp_contDiffOn coeff₂).neg
  have ws (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>W y i j) O :=
    ContDiffOn.sum (fun k _=>(cs k).mul (fs k i j))
  have mr : ContDiffOn ℝ ∞ (fun y=>(μ y).re) O := Complex.reCLM.contDiff.comp_contDiffOn mS
  have mi : ContDiffOn ℝ ∞ (fun y=>(μ y).im) O := Complex.imCLM.contDiff.comp_contDiffOn mS
  have iu : ContDiffOn ℝ ∞ (fun y=>(1:ℂ)/U y) O :=
    actual_finite_complex_division_smooth_from_its_nonzero_physical_divisor contDiffOn_const Us Un
  have beta : ContDiffOn ℝ ∞ (fun y=>(1-1/U y : ℂ).im/2) O :=
    (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub iu)).div
      contDiffOn_const (fun _ _=>by norm_num)
  have rs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>R y i j) O :=
    ((mi.mul (fs 2 i j)).add (mr.mul (fs 3 i j))).sub (beta.mul (ws i j))
  refine ⟨ws,rs,bs,?_⟩
  intro y hy i j
  have wrev : W y i j= -W y j i := by
    change (∑ k : Ix4,_) = -(∑ k : Ix4,_)
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [alt y hy k (L y i) (L y j),mul_neg]
  change (μ y).im*F 2 y (L y i) (L y j)+(μ y).re*F 3 y (L y i) (L y j)-
    ((1-1/U y : ℂ).im/2)*W y i j=
    -((μ y).im*F 2 y (L y j) (L y i)+(μ y).re*F 3 y (L y j) (L y i)-
    ((1-1/U y : ℂ).im/2)*W y j i)
  rw [wrev,alt y hy 2 (L y i) (L y j),alt y hy 3 (L y i) (L y j)] <;> ring

#print axioms the_original_signed_finite_fields_and_the_true_graph_jet_give_smooth_inward_form_and_covector_rows_in_their_own_room
end
end EMClassification.Tod3.C30RSeatFlux
