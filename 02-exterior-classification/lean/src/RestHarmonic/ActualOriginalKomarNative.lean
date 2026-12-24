import integration_tod3.RestActualOriginalKomarSmooth

/-! The very same physical corrected Komar form, with the original
g,T,F and the actual Maxwell primitives, is smooth, alternating and
closed in every exterior chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Recovery Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_Killing_two_original_smooth
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun z=>coordTensor (actualOriginalKillingTensor H) p z i j)
      (extChartAt STModel p).target := by
  let U := (extChartAt STModel p).target
  let G := coordTensor H.g p
  let V := writtenGenerator H.flow p
  have vC (a : Ix4) : ContDiffOn ℝ ∞ (fun z=>V z a) U :=
    (axisRead a).contDiff.comp_contDiffOn (rest_mass_actual_original_Killing_generator_smooth H p)
  have gC := actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p
  have uC (i : Ix4) : ContDiffOn ℝ ∞ (fun z=>writtenKillingOne G V z i) U := by
    simp only [writtenKillingOne,chartB_eval]
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    exact (gC a b).mul ((vC a).mul contDiffOn_const)
  have P (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>chartPartial (fun w=>writtenKillingOne G V w j) z i) U :=
    ((uC j).fderiv_of_isOpen (m:=(∞ : ℕ∞ω)) (isOpen_extChartAt_target p) (by simp)).clm_apply contDiffOn_const
  have W : ContDiffOn ℝ ∞ (fun z=>writtenKillingTwo G V z i j) U := (P i j).sub (P j i)
  exact W.congr (fun z hz=>actualKillingTwo_is_exteriorOne H p z hz i j)

theorem rest_mass_actual_physical_Maxwell_primitive_is_smooth
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M) (a : M→ℝ) (p : M)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B p z i j)
      ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' H.outside))
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (B y (H.T y))) :
    ContDiffOn ℝ ∞ (a ∘ (extChartAt STModel p).symm)
      ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' H.outside) := by
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' H.outside
  let V := writtenGenerator H.flow p
  let Q := physicalOneCoord B H.T p
  have OU : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) H.actualOutside_isOpen
  have vC (i : Ix4) : ContDiffOn ℝ ∞ (fun z=>V z i) U :=
    ((axisRead i).contDiff.comp_contDiffOn (rest_mass_actual_original_Killing_generator_smooth H p)).mono inter_subset_left
  have QC (i : Ix4) : ContDiffOn ℝ ∞ (fun z=>Q z (eAxis i)) U := by
    have E : ContDiffOn ℝ ∞
        (fun z=>∑ j : Ix4,V z j*coordTensor B p z j i) U := by
      apply ContDiffOn.sum
      intro j _
      exact (vC j).mul (hB j i)
    exact E.congr (fun z hz=>physicalOneCoord_actual_contract H B p z hz.1 i)
  have hQC : ContDiffOn ℝ ∞ Q U := by
    have f : ContDiffOn ℝ ∞ (fun z=>∑ i : Ix4,Q z (eAxis i) • axisRead i) U := by
      apply ContDiffOn.sum
      intro i _
      exact (QC i).smul contDiffOn_const
    refine f.congr ?_
    intro z _
    apply ContinuousLinearMap.ext
    intro u
    have R := congrArg (Q z) (sum_smul_eAxis u)
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] at R ⊢
    rw [←R]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  exact actual_native_recovery_contDiff_of_given_fderiv U OU (a ∘ e.symm) Q
    (fun z hz=>actualOriginalPrimitive_chartDerivative H B a p z hz.1 (ha _ hz.2)) hQC

theorem rest_mass_actual_original_corrected_Komar_two_native
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M→ℝ)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (p : M) :
    let U := (extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' H.outside
    let B := coordTensor (actualCorrectedTwistTwo H o a b) p
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) ∧
    (∀ z∈U,(B z).transpose= -B z ∧ exteriorDerivative B z=0) := by
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' H.outside
  let F := coordTensor H.F p
  let G := coordTensor (actualOrientedDual o H.g H.F) p
  let K := actualOriginalKillingTensor H
  let L := coordTensor (actualOrientedDual o H.g K) p
  let B := coordTensor (actualCorrectedTwistTwo H o a b) p
  have Fs (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>F z i j) U :=
    (actualWrittenMetric_coefficient_contDiffOn H.F H.F_smooth p i j).mono inter_subset_left
  have Gs := rest_mass_actual_original_oriented_dual_smooth H.actualOutside_isOpen o H.g H.F H.lorentz H.g_smooth p Fs
  have Ls := rest_mass_actual_original_oriented_dual_smooth H.actualOutside_isOpen o H.g K H.lorentz H.g_smooth p
    (fun i j=>(rest_mass_actual_Killing_two_original_smooth H p i j).mono inter_subset_left)
  have aS := rest_mass_actual_physical_Maxwell_primitive_is_smooth H H.F a p Fs ha
  have bS := rest_mass_actual_physical_Maxwell_primitive_is_smooth H (actualOrientedDual o H.g H.F) b p Gs hb
  refine ⟨?_,?_⟩
  · intro i j
    have P : ContDiffOn ℝ ∞ (fun z=>L z i j-2*(a (e.symm z)*G z i j-b (e.symm z)*F z i j)) U :=
      (Ls i j).sub (contDiffOn_const.mul ((aS.mul (Gs i j)).sub (bS.mul (Fs i j))))
    refine P.congr ?_
    intro z _
    have E := congrArg (fun C : Matrix Ix4 Ix4 ℝ=>C i j) (actualOldCorrectedIm_is_physical H o a b p z)
    calc
      _=actualOldCorrectedIm H o a b p z i j := E.symm
      _=_ := by
        unfold actualOldCorrectedIm correctedByTwo scalarCov2
        change L z i j-2*(a (e.symm z)*G z i j+(-b (e.symm z))*F z i j)=_
        ring
  · intro z hz
    have P := (actual_oldCorrected_pair_production H o a b p z hz.1 hz.2
      (ha _ hz.2) (hb _ hz.2)).2
    have E : actualOldCorrectedIm H o a b p=B := funext (actualOldCorrectedIm_is_physical H o a b p)
    rw [E] at P
    refine ⟨P.2.1,?_⟩
    funext i j k
    exact P.2.2 i j k

#print axioms rest_mass_actual_Killing_two_original_smooth
#print axioms rest_mass_actual_physical_Maxwell_primitive_is_smooth
#print axioms rest_mass_actual_original_corrected_Komar_two_native
end
end EMClassification.Tod3.RestHarmonic
