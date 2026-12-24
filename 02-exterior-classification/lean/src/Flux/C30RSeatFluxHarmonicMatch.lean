import _native_ldh_flux_15.C30RSeatFluxFinal
import _native_ldh_flux_15.C30RSeatFluxMarkedRoom

/-! Raw Ernst and phased Maxwell *germs* in the actual selected affine box
are determined on the one original harmonic end, for every genuine orbit
section, independently of its clock and without prescribed potential data. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


def JointOriginalHarmonicMark (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (R:ℝ)
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):Prop:=
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  k.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ k k.source ∧
    ContMDiffOn CutModel CutModel ∞ k.symm k.target ∧
    ∀(σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen), (∀q,H.actualOrbitProjection (σ q)=q) →
      ∀y∈k.target, D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ y)=knActualRawPhysicalMarkedErnst H D (σ (k.symm y)).val ∧
        D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ y)=knActualOriginalCoulombPotentialAt H D (σ (k.symm y)).val

theorem one_original_ADM_tail_mark_reads_both_complex_potentials_on_every_actual_section
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ):
    ∃R≥D.productRadius,∃k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      JointOriginalHarmonicMark H D R k := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  obtain ⟨R,lb,k,tar,ks,ki,physical⟩:=rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  refine ⟨R,lb,k,tar,ks,ki,?_⟩
  intro σ sec y hy
  have fy:D.productRadius<‖y‖:=lb.trans_lt (by simpa only [tar,mem_setOf_eq] using hy)
  obtain ⟨_,amount,ernst⟩:=kn_actual_the_same_raw_time_normalized_electric_magnetic_pair_and_genuine_Ernst_are_registered_on_the_original_harmonic_tail_before_selecting_the_charge_phase H τ D y fy
  rw [←physical y hy] at amount ernst
  let q:=k.symm y
  let v:=σ q
  let w:=D.product.symm v
  have hw:D.product (w.1,w.2)=v:=D.product.apply_symm_apply v
  have oq:q=w.2:=by rw [←sec q];change H.actualOrbitProjection v=w.2;rw [←hw,D.orbit]
  have evt:v.val=H.flow.eval w.1 (D.product (0,w.2)).val:=hw ▸ D.flow w.1 w.2
  have er:knActualRawPhysicalMarkedErnst H D (D.product (0,q)).val=knActualRawPhysicalMarkedErnst H D v.val:=by
    rw [oq,evt,kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D _ (D.product (0,w.2)).property]
  have co:knActualOriginalCoulombPotentialAt H D (D.product (0,q)).val=knActualOriginalCoulombPotentialAt H D v.val:=by
    have em:=D.potentialsStationary _ (D.product (0,w.2)).property w.1
    rw [oq,evt];simp [knActualOriginalCoulombPotentialAt,em.1,em.2]
  exact ⟨ernst.trans er,amount.trans co⟩

theorem a_true_selected_affine_room_carries_the_correct_ADM_Ernst_and_Maxwell_pullback_germs_on_every_overlap
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {R:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R k)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y:SpaceModel)
    (hy:y∈k.target) (inside:k.symm y∈e.source) (phase:ℂ):
    let α:=D.a⁻¹
    let src:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let q:=k.symm y
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    ∀N:ActualAffinePhysicalBox H' pt,(∀z,(N.read z).val=src z) →
      let Er:=knActualRawPhysicalMarkedErnst H D ∘ src
      let Φ:=fun z:E=>phase*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
      let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
      let I:=fun z=>restTimeWrittenSlice 0 (e (k.symm z))
      (fun z=>Er (I z))=ᶠ[𝓝 y] (fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)) ∧
        (fun z=>Φ (I z))=ᶠ[𝓝 y] (fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α src H' reg q pt N read Er Φ ψ I
  have cur:∀ᶠz in 𝓝 y,k.symm z∈e.source:=k.symm.continuousAt hy (e.open_source.mem_nhds inside)
  have kt:∀ᶠz in 𝓝 y,z∈k.target:=k.open_target.mem_nhds hy
  have good:∀ᶠz in 𝓝 y,z∈k.target∧k.symm z∈e.source:=kt.and cur
  have lift:= (kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ H D σ sec e).1
  have atz(z:SpaceModel)(zsrc:k.symm z∈e.source):src (I z)=(σ (k.symm z)).val:=by
    change src (restTimeWrittenSlice 0 (e (k.symm z)))=_
    calc _=(σ (e.symm (e (k.symm z)))).val:=lift (e (k.symm z))
         _=_:=by rw [e.left_inv zsrc]
  constructor
  · filter_upwards [good] with z hz
    change knActualRawPhysicalMarkedErnst H D (src (I z))=_
    rw [atz z hz.2]
    exact (mark.2.2.2 σ sec z hz.1).1.symm
  · filter_upwards [good] with z hz
    have v:N.originalPhi (fun u=>α*D.electric u) (fun u=>α*D.magnetic u) (I z)=
        knActualOriginalCoulombPotentialAt H D (σ (k.symm z)).val:=by
      change Complex.mk (α*D.electric (N.read (I z)).val) (α*D.magnetic (N.read (I z)).val)=_
      rw [read,atz z hz.2];rfl
    exact congrArg (phase*·) (v.trans (mark.2.2.2 σ sec z hz.1).2.symm)

#print axioms one_original_ADM_tail_mark_reads_both_complex_potentials_on_every_actual_section
#print axioms a_true_selected_affine_room_carries_the_correct_ADM_Ernst_and_Maxwell_pullback_germs_on_every_overlap
end
end EMClassification.Tod3.C30RSeatFlux
