import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FULL_TILTED_JET_FLUX_IS_SMOOTH_ON_ITS_OWN_METRIC_INVERSE_AND_PRESSURE_R6

namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.SpinWeak
  EMClassification.Tod3.SpinClifford EMClassification.Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

abbrev ActualGraphParameterJet := ℝ × ActualGraphFullJet

def actualGraphNativeFullJetParameterEvent (z : ActualGraphParameterJet) :
    ℝ×SpaceTimeModel := (z.1,actualGraphNativeFullJetEvent z.2)

theorem actualGraph_parameter_vertical_partial_reads_joint_physical_derivative
    (F : ActualGraphParameterJet→ℝ) (s : ℝ) (j v : ActualGraphFullJet)
    (D : DifferentiableAt ℝ F (s,j)) :
    fderiv ℝ (fun a=>F (s,a)) j v=fderiv ℝ F (s,j) (0,v) := by
  let L := ContinuousLinearMap.inr ℝ ℝ ActualGraphFullJet
  have A : HasFDerivAt (fun a : ActualGraphFullJet=>(s,a)) L j := by
    exact (hasFDerivAt_const (c:=s) j).prodMk (hasFDerivAt_id j)
  have B := D.hasFDerivAt.comp j A
  change HasFDerivAt (fun a : ActualGraphFullJet=>F (s,a))
    ((fderiv ℝ F (s,j)).comp L) j at B
  rw [B.fderiv]
  rfl

set_option maxHeartbeats 12000000 in
/-- The smooth parameter is not a new spacetime differentiation
direction. We first write the physical four-current jointly for the
original family, then differentiate at parameter component zero.
This yields its genuine height source and each slope derivative
jointly, including when the chart time is not the stationary time. -/
theorem actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gN : ∀ z∈U,(G z.1 z.2).det<0)
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2) :
    (∀ i : Ix4,ContDiffOn ℝ ∞
      (fun z : ActualGraphParameterJet=>actualGraphVerticalFrozenJetFlux (G z.1) i z.2) O) ∧
    ContDiffOn ℝ ∞ (fun z : ActualGraphParameterJet=>actualGraphVerticalOriginalLowerSource (G z.1) z.2) O ∧
    (∀ i : Ix4,ContDiffOn ℝ ∞ (fun z : ActualGraphParameterJet=>
      fderiv ℝ (actualGraphVerticalFrozenJetFlux (G z.1) i) z.2) O) ∧
    ContDiffOn ℝ ∞ (fun z : ActualGraphParameterJet=>
      fderiv ℝ (actualGraphVerticalOriginalLowerSource (G z.1)) z.2) O := by
  let A := fun z : ActualGraphParameterJet=>G z.1 (actualGraphNativeFullJetEvent z.2)
  let Q := fun z=>(A z)⁻¹
  let p (i : Ix3) (z : ActualGraphParameterJet) := z.2.2.2 i
  have evS : ContDiff ℝ ∞ actualGraphNativeFullJetParameterEvent :=
    contDiff_fst.prodMk (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.comp contDiff_snd)
  have γ (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>A z i j) O :=
    (gS i j).comp evS.contDiffOn EV
  have neg (z : ActualGraphParameterJet) (Z : z∈O) : (A z).det<0 :=
    gN (actualGraphNativeFullJetParameterEvent z) (EV Z)
  have nz : ∀ z∈O,(A z).det≠0 := fun z Z=>(neg z Z).ne
  have qS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>Q z i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn _ A γ nz i j
  have pS (i : Ix3) : ContDiffOn ℝ ∞ (p i) O :=
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have part (i : Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ j : Ix3,Q z i j.succ*p j z) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphParameterJet)
      (Finset.univ : Finset Ix3) (fun j z=>Q z i j.succ*p j z)
      (fun j _=>(qS i j.succ).mul (pS j))
  have square : ContDiffOn ℝ ∞
      (fun z=>∑ i : Ix3,∑ j : Ix3,Q z i.succ j.succ*p i z*p j z) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphParameterJet) (Finset.univ : Finset Ix3)
      (fun i z=>∑ j : Ix3,Q z i.succ j.succ*p i z*p j z) (fun i _=>
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphParameterJet) (Finset.univ : Finset Ix3)
        (fun j z=>Q z i.succ j.succ*p i z*p j z) (fun j _=>((qS i.succ j.succ).mul (pS i)).mul (pS j)))
  have presS : ContDiffOn ℝ ∞
      (fun z : ActualGraphParameterJet=>actualGraphNativeFullJetPressure (G z.1) z.2) O :=
    (((contDiffOn_const (c:=(0:ℝ))).sub (qS 0 0)).add ((contDiffOn_const (c:=(2:ℝ))).mul (part 0))).sub square
  have pr : ContDiffOn ℝ ∞
      (fun z : ActualGraphParameterJet=>Real.sqrt (actualGraphNativeFullJetPressure (G z.1) z.2)) O :=
    presS.sqrt (fun z Z=>(press z Z).ne')
  have vol : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (-(A z).det)) O :=
    (actualMatrix_det_contDiffOn _ A γ).neg.sqrt (fun z Z=>neg_ne_zero.mpr (nz z Z))
  let F (i : Ix4) (z : ActualGraphParameterJet) := actualGraphVerticalFrozenJetFlux (G z.1) i z.2
  let D (z : ActualGraphParameterJet) := actualGraphVerticalOriginalLowerSource (G z.1) z.2
  have fs (i : Ix4) : ContDiffOn ℝ ∞ (F i) O := by
    apply (vol.mul (((part i).sub (qS i 0)).div pr (fun z Z=>Real.sqrt_ne_zero'.mpr (press z Z)))).congr
    intro z Z
    change Real.sqrt |(A z).det| *
      (((∑ j : Ix3,Q z i j.succ*p j z)-Q z i 0)/
        Real.sqrt (actualGraphNativeFullJetPressure (G z.1) z.2))=_
    rw [abs_of_neg (neg z Z)]
    rfl
  let L := ContinuousLinearMap.inr ℝ ℝ ActualGraphFullJet
  have nativePartial {a : ActualGraphParameterJet→ℝ} (aS : ContDiffOn ℝ ∞ a O) :
      ContDiffOn ℝ ∞ (fun z : ActualGraphParameterJet=>fderiv ℝ (fun t=>a (z.1,t)) z.2) O := by
    let C : (ActualGraphParameterJet→L[ℝ]ℝ)→L[ℝ](ActualGraphFullJet→L[ℝ]ℝ) :=
      (ContinuousLinearMap.compL ℝ ActualGraphFullJet ActualGraphParameterJet ℝ).flip L
    have E : ContDiffOn ℝ ∞ (fun z=>C (fderiv ℝ a z)) O :=
      C.contDiff.comp_contDiffOn (aS.fderiv_of_isOpen O.isOpen (m:=∞) (by simp))
    apply E.congr
    intro z Z
    apply ContinuousLinearMap.ext
    intro v
    exact actualGraph_parameter_vertical_partial_reads_joint_physical_derivative a z.1 z.2 v
      ((aS.contDiffAt (O.isOpen.mem_nhds Z)).differentiableAt (by simp))
  have Zs (i : Ix4) : ContDiffOn ℝ ∞ (fun z : ActualGraphParameterJet=>
      actualGraphVerticalFrozenJetTimeSource (G z.1) i z.2) O := by
    apply ((nativePartial (fs i)).clm_apply (contDiffOn_const (c:=actualGraphFullJetTimeAxis))).congr
    intro z Z
    apply actualGraph_full_jet_time_partial_reads_same_frozen_column
    have A := (fs i).contDiffAt (O.isOpen.mem_nhds Z)
    have H : ContDiffAt ℝ ∞ (fun q : ActualGraphFullJet=>(z.1,q)) z.2 :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (A.comp z.2 H).differentiableAt (by simp)
  have DS : ContDiffOn ℝ ∞ D O := by
    let f (i : Ix3) (z : ActualGraphParameterJet) :=
      actualGraphVerticalFrozenJetTimeSource (G z.1) i.succ z.2*p i z
    have T (i : Ix3) : ContDiffOn ℝ ∞ (f i) O := (Zs i.succ).mul (pS i)
    exact (actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphParameterJet)
      Finset.univ f (fun i _=>T i)).sub (Zs 0)
  exact ⟨fs,DS,fun i=>nativePartial (fs i),nativePartial DS⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_parameter_vertical_partial_reads_joint_physical_derivative
#print axioms EMClassification.Tod4.actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source
