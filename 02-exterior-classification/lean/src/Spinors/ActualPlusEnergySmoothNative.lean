import integration_tod3.SpinActualMarkedGrowingRellichPacket

/-! The plus-connection energy of the true written growing test
is a smooth scalar on its original chart, before extending any
of its measurable prices off that window. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12300000

theorem actual_local_native_spinCov_smooth
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (sy : ∀ y∈O,∀ a b,h y a b=h y b a)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) O)
    (i : Ix3) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>actualNativeSpinCov h i z y a) O := by
  let g (j : Ix3) : SpaceModel→ℂ := fun y=>(actualNativeSpinFrameGamma h y i j/2:ℝ)
  have gg (j : Ix3) : ContDiffOn ℝ ∞ (g j) O :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((actual_native_spin_coefficient_smooth O Oo h H sy po i j).div_const 2)
  have U (j : Ix3) (b : Fin 2) : ContDiffOn ℝ ∞ (fun y=>cl j (z y) b) O := by
    fin_cases j <;> fin_cases b
    · exact contDiffOn_const.mul (Z 1)
    · exact contDiffOn_const.mul (Z 0)
    · exact Z 1
    · exact (Z 0).neg
    · exact contDiffOn_const.mul (Z 0)
    · exact contDiffOn_const.mul (Z 1)
  have V (j k : Ix3) (b : Fin 2) : ContDiffOn ℝ ∞ (fun y=>cl j (cl k (z y)) b) O := by
    fin_cases j <;> fin_cases b
    · exact contDiffOn_const.mul (U k 1)
    · exact contDiffOn_const.mul (U k 0)
    · exact U k 1
    · exact (U k 0).neg
    · exact contDiffOn_const.mul (U k 0)
    · exact contDiffOn_const.mul (U k 1)
  exact (((Z a).fderiv_of_isOpen Oo (by simp : ∞+1≤∞)).clm_apply contDiffOn_const).add
    ((((gg 0).mul (V 0 1 a)).add ((gg 1).mul (V 0 2 a))).add ((gg 2).mul (V 1 2 a)))

theorem actual_native_plus_energy_is_smooth_on_own_chart
    (O : Set SpaceModel) (Oo : IsOpen O) (h : SpatialCov2) (E : SpaceModel→Tangent)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (sy : ∀ y∈O,∀ a b,h y a b=h y b a)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (ES : ∀ j,ContDiffOn ℝ ∞ (fun y=>E y j) O)
    (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (Z : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) O)
    (T : ContDiffOn ℝ ∞ τ O) (T₀ : ∀ y∈O,0<τ y) :
    ContDiffOn ℝ ∞ (fun y=>∑ i : Ix3,sqSpin (actualNativeNormalizedPlusJet h z τ y (E y) i)) O := by
  let q := fun y=>normalizedSpin (actualNativeRegSpinF z τ y) (z y)
  have QS : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) O :=
    actual_native_locally_normalized_spinor_smooth O z τ Z T T₀
  have F := (actual_native_spin_frames_smooth O h H sy po).2
  have D (i : Ix3) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>actualNativeOrthoSpinFirst h q y i j) O := by
    simp only [actualNativeOrthoSpinFirst,Finset.sum_apply,Pi.smul_apply]
    exact ContDiffOn.sum fun k _=>(F k i).smul (actual_local_native_spinCov_smooth O Oo h H sy po q QS k j)
  have K (i : Ix3) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>cl i (q y) j) O := by
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const.mul (QS 1)
    · exact contDiffOn_const.mul (QS 0)
    · exact QS 1
    · exact (QS 0).neg
    · exact contDiffOn_const.mul (QS 0)
    · exact contDiffOn_const.mul (QS 1)
  have R (i : Ix3) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>actualNativeNormalizedPlusJet h z τ y (E y) i j) O := by
    change ContDiffOn ℝ ∞ (fun y=>actualNativeOrthoSpinFirst h q y i j+
      (1/2:ℂ) • clV (E y) (cl i (q y)) j) O
    have A : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(1/2:ℂ)) O := contDiffOn_const
    exact (D i j).add (A.smul
      (actual_native_Clifford_smooth_two_local_fields O E (fun y=>cl i (q y)) ES (K i) j))
  exact ContDiffOn.sum fun i _=>actual_native_hRe_components_smooth O _ _ (R i) (R i)

#print axioms actual_local_native_spinCov_smooth
#print axioms actual_native_plus_energy_is_smooth_on_own_chart
end
end EMClassification.Tod3.SpinClifford
