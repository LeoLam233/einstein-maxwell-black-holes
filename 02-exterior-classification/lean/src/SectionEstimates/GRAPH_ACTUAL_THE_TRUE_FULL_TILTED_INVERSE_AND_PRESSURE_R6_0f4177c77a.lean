import TOD4_GRAPH_ACTUAL_VERTICAL_FULL_JET_TIME_SOURCE_SMOOTH_R2
import integration_tod3.RestActualTimelikeCoefficientDomain

import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_PHYSICAL_EXTENDED_GRAPH_NORMAL_IS_FULLY_SMOOTH_THROUGHOUT_ITS_TRUE_PRESSURE_ROOM_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

def actualGraphNativeFullJetEvent (J : ActualGraphFullJet) : SpaceTimeModel :=
  actualAxisRepack.symm (J.2.1,J.1)

def actualGraphNativeFullJetPressure (G : Cov2) (J : ActualGraphFullJet) : ℝ :=
  stationaryGraphPressure G (fun _ i=>J.2.2 i) (actualGraphNativeFullJetEvent J)

theorem actualGraph_native_cut_jet_reads_the_true_smooth_original_event :
    ContDiff ℝ ∞ actualGraphNativeFullJetEvent :=
  actualAxisRepack.symm.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)

set_option maxHeartbeats 6700000 in
/-- The real nonstationary frozen slope flux is smooth
on the exact intrinsic full jet: same metric, physical
time and space event, and same covector. It is not an
abstract elliptic coefficient supplied independently of the
exhaustion metrics. The time source then differentiates
this same smooth field. -/
theorem actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet
    (G : Cov2) (U : Set SpaceTimeModel) (O : Opens ActualGraphFullJet)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U)
    (gN : ∀ x∈U,(G x).det<0)
    (event : MapsTo actualGraphNativeFullJetEvent O U)
    (press : ∀ J∈O,0<actualGraphNativeFullJetPressure G J) :
    (∀ i,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O)∧
    ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) O := by
  let A := G∘actualGraphNativeFullJetEvent
  let Q := fun J=>(A J)⁻¹
  let p := fun (j : Ix3) (J : ActualGraphFullJet)=>J.2.2 j
  have γ (i j : Ix4) : ContDiffOn ℝ ∞ (fun J=>A J i j) O :=
    (gS i j).comp actualGraph_native_cut_jet_reads_the_true_smooth_original_event.contDiffOn event
  have nz : ∀ J∈O,(A J).det≠0 := fun J H=>(gN _ (event H)).ne
  have qS (i j : Ix4) : ContDiffOn ℝ ∞ (fun J=>Q J i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn _ A γ nz i j
  have pS (j : Ix3) : ContDiffOn ℝ ∞ (p j) O :=
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) j).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have part (i : Ix4) : ContDiffOn ℝ ∞ (fun J=>∑ j : Ix3,Q J i j.succ*p j J) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphFullJet) (Finset.univ : Finset Ix3)
      (fun j J=>Q J i j.succ*p j J) (fun j _=>(qS i j.succ).mul (pS j))
  have square : ContDiffOn ℝ ∞
      (fun J=>∑ i : Ix3,∑ j : Ix3,Q J i.succ j.succ*p i J*p j J) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphFullJet) (Finset.univ : Finset Ix3)
      (fun i J=>∑ j : Ix3,Q J i.succ j.succ*p i J*p j J) (fun i _=>
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphFullJet) (Finset.univ : Finset Ix3)
        (fun j J=>Q J i.succ j.succ*p i J*p j J) (fun j _=>((qS i.succ j.succ).mul (pS i)).mul (pS j)))
  have pressS : ContDiffOn ℝ ∞ (actualGraphNativeFullJetPressure G) O :=
    (((contDiffOn_const (c:=(0:ℝ))).sub (qS 0 0)).add ((contDiffOn_const (c:=(2:ℝ))).mul (part 0))).sub square
  have pr : ContDiffOn ℝ ∞ (fun J=>Real.sqrt (actualGraphNativeFullJetPressure G J)) O :=
    pressS.sqrt (fun J H=>(press J H).ne')
  have vol : ContDiffOn ℝ ∞ (fun J=>Real.sqrt (- (A J).det)) O :=
    (actualMatrix_det_contDiffOn _ A γ).neg.sqrt (fun J H=>neg_ne_zero.mpr (nz J H))
  have flux (i : Ix4) : ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O := by
    have Z := vol.mul (((part i).sub (qS i 0)).div pr (fun J H=>Real.sqrt_ne_zero'.mpr (press J H)))
    apply Z.congr
    intro J H
    change Real.sqrt |(A J).det| *
      (((∑ j : Ix3,Q J i j.succ*p j J)-Q J i 0)/Real.sqrt (actualGraphNativeFullJetPressure G J))=_
    have hA : (A J).det<0 := gN _ (event H)
    rw [abs_of_neg hA]
    rfl
  exact ⟨flux,actualGraph_real_regraph_time_source_smooth_on_actual_open_jet G O flux⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_native_cut_jet_reads_the_true_smooth_original_event
#print axioms EMClassification.Tod4.actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet
