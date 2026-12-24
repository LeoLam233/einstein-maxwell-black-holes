import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FULL_TILTED_JET_FLUX_IS_SMOOTH_ON_ITS_OWN_METRIC_INVERSE_AND_PRESSURE_R6
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

set_option maxHeartbeats 6800000 in
/-- On the actual ambient room the smooth metric and its true
inverse make the finite full-jet pressure continuous. Thus the
true pressure at the chosen tilted graph pays its own open jet
neighborhood and all frozen-flux derivatives. No external
regularity bound on independently posited flux functions is
required. -/
theorem actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
    (G : Cov2) (U : Set SpaceTimeModel) (UO : IsOpen U)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (gN : ∀ z∈U,(G z).det<0)
    (u : SpaceModel→ℝ) (x : SpaceModel)
    (X : actualStationaryGraphWrittenInclusion u x∈U)
    (P : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u) (actualStationaryGraphWrittenInclusion u x)) :
    ∃ O : Opens ActualGraphFullJet,actualGraphFullJetDisplay u x∈O ∧
      (∀ i,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O) ∧
      ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) O := by
  let V := actualGraphNativeFullJetEvent ⁻¹' U
  have VO : IsOpen V := UO.preimage actualGraph_native_cut_jet_reads_the_true_smooth_original_event.continuous
  let A := G∘actualGraphNativeFullJetEvent
  let B := fun J=>(A J)⁻¹
  let p := fun (i : Ix3) (J : ActualGraphFullJet)=>J.2.2 i
  have γ (i j : Ix4) : ContDiffOn ℝ ∞ (fun J=>A J i j) V :=
    (gS i j).comp actualGraph_native_cut_jet_reads_the_true_smooth_original_event.contDiffOn (fun _ Z=>Z)
  have NZ : ∀ J∈V,(A J).det≠0 := fun J Z=>(gN _ Z).ne
  have b (i j : Ix4) : ContDiffOn ℝ ∞ (fun J=>B J i j) V :=
    actualMatrix_inverse_coefficient_contDiffOn V A γ NZ i j
  have s (i : Ix3) : ContDiffOn ℝ ∞ (p i) V :=
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  have first : ContDiffOn ℝ ∞ (fun J=>∑ i : Ix3,B J 0 i.succ*p i J) V :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room V (Finset.univ : Finset Ix3)
      (fun i J=>B J 0 i.succ*p i J) (fun i _=>(b 0 i.succ).mul (s i))
  have second : ContDiffOn ℝ ∞ (fun J=>∑ i : Ix3,∑ j : Ix3,B J i.succ j.succ*p i J*p j J) V :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room V (Finset.univ : Finset Ix3)
      (fun i J=>∑ j : Ix3,B J i.succ j.succ*p i J*p j J) (fun i _=>
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room V (Finset.univ : Finset Ix3)
        (fun j J=>B J i.succ j.succ*p i J*p j J) (fun j _=>((b i.succ j.succ).mul (s i)).mul (s j)))
  have gP : ContDiffOn ℝ ∞ (actualGraphNativeFullJetPressure G) V :=
    (((contDiffOn_const (c:=(0:ℝ))).sub (b 0 0)).add
      ((contDiffOn_const (c:=(2:ℝ))).mul first)).sub second
  let O : Opens ActualGraphFullJet :=
    ⟨V∩(actualGraphNativeFullJetPressure G) ⁻¹' Ioi (0:ℝ),
      gP.continuousOn.isOpen_inter_preimage VO isOpen_Ioi⟩
  have slope : actualGraphVerticalPhysicalSlope u (actualStationaryGraphWrittenInclusion u x)=
      fun k=>(actualGraphFullJetDisplay u x).2.2 k := by
    unfold actualGraphVerticalPhysicalSlope actualStationaryGraphWrittenInclusion actualGraphFullJetDisplay
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have actual : actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x)=
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u) (actualStationaryGraphWrittenInclusion u x) := by
    unfold actualGraphNativeFullJetPressure
    change stationaryGraphPressure G (fun _ k=>(actualGraphFullJetDisplay u x).2.2 k)
      (actualStationaryGraphWrittenInclusion u x)=_
    simp only [stationaryGraphPressure,slope]
  have XO : actualGraphFullJetDisplay u x∈O := ⟨X,by
    change 0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x)
    rw [actual]
    exact P⟩
  obtain ⟨F,T⟩ := actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet
    G U O gS gN (fun _ Z=>Z.1) (fun _ Z=>Z.2)
  exact ⟨O,XO,F,T⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
