import TOD4_TOD5_S1_ACTUAL_GENUINE_AMBIENT_FORWARD_RETURN_DIFFEO_PAYS_AN_INVERTIBLE_JET_IN_THE_SAME_TRUE_NATIVE_SOURCE_AND_TARGET_R2
import TOD4_S1_ACTUAL_THICKENED_PROJECTION_SAME_CLOSED_FIRST_JET

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

set_option maxHeartbeats 3000000 in
/-- A smooth physical extension that agrees with the true local
return on the open copied side retains not just its value but
its invertible native first jet at the limit point of that same
side. The ambient source and target charts are the actual ones,
not a separately postulated smooth inverse of the glued map. -/
theorem actualS1_smooth_physical_extension_preserves_the_same_closed_return_value_and_native_inverse_jet
    (π : M→M) (E : OpenPartialHomeomorph M M) (O U : Set M)
    (Oo : IsOpen O) (Uo : IsOpen U) (_UO : U⊆O)
    (PS : ContMDiffOn STModel STModel ∞ π O)
    (ES : ContMDiffOn STModel STModel ∞ E E.source)
    (IS : ContMDiffOn STModel STModel ∞ E.symm E.target)
    (same : EqOn π E U) (x : M) (X : x∈O) (XE : x∈E.source)
    (XC : x∈closure U) (p q : M) (XP : x∈(extChartAt STModel p).source)
    (XQ : E x∈(extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    π x=E x ∧ ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      HasFDerivAt (f∘π∘e.symm) J.toContinuousLinearMap (e x) := by
  intro e f
  have PC := (PS.contMDiffAt (Oo.mem_nhds X)).continuousAt
  have EC := (ES.contMDiffAt (E.open_source.mem_nhds XE)).continuousAt
  have val : π x=E x := by
    let _ : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp XC
    have E' : π=ᶠ[𝓝[U] x] E := mem_of_superset self_mem_nhdsWithin same
    exact tendsto_nhds_unique PC.continuousWithinAt (EC.continuousWithinAt.congr' E'.symm)
  let B := O∩E.source
  have Bo : IsOpen B := Oo.inter E.open_source
  let Q := (B∩π ⁻¹' f.source)∩(B∩(E : M→M) ⁻¹' f.source)
  have Qo : IsOpen Q :=
    (((PS.continuousOn).mono inter_subset_left).isOpen_inter_preimage Bo (isOpen_extChartAt_source q)).inter
      (((ES.continuousOn).mono inter_subset_right).isOpen_inter_preimage Bo (isOpen_extChartAt_source q))
  have xQ : x∈Q := ⟨⟨⟨X,XE⟩,by change π x∈f.source; rw [val]; exact XQ⟩,⟨⟨X,XE⟩,XQ⟩⟩
  let A := e.target∩e.symm ⁻¹' Q
  have Ao : IsOpen A := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) Qo
  let A₀ := A∩e.symm ⁻¹' U
  have Ao₀ : IsOpen A₀ := ((continuousOn_extChartAt_symm p).mono inter_subset_left).isOpen_inter_preimage Ao Uo
  let z := e x
  have ex : e.symm z=x := e.left_inv XP
  have zA : z∈A := ⟨e.map_source XP,by change e.symm z∈Q; rwa [ex]⟩
  have zC : z∈closure A₀ := by
    apply mem_closure_iff_nhds.mpr
    intro S SN
    have eC := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds XP)
    have N : e ⁻¹' S∩(Q∩e.source)∈𝓝 x :=
      inter_mem (eC.tendsto SN) ((Qo.inter (isOpen_extChartAt_source p)).mem_nhds ⟨xQ,XP⟩)
    obtain ⟨y,Y,YU⟩ := mem_closure_iff_nhds.mp XC (e ⁻¹' S∩(Q∩e.source)) N
    have B' : e.symm (e y)=y := e.left_inv Y.2.2
    refine ⟨e y,Y.1,⟨e.map_source Y.2.2,?_⟩,?_⟩
    · change e.symm (e y)∈Q
      rw [B']
      exact Y.2.1
    · change e.symm (e y)∈U
      rw [B']
      exact YU
  let F : SpaceTimeModel→SpaceTimeModel := f∘π∘e.symm
  let G : SpaceTimeModel→SpaceTimeModel := f∘E∘e.symm
  have fS : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ f f.source := by
    simpa only [f,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞
        (extChartAt STModel q) (chartAt SpaceTimeModel q).source)
  have eS : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm A :=
    (contMDiffOn_extChartAt_symm p).mono (show A⊆e.target from inter_subset_left)
  have FS : ContDiffOn ℝ ∞ F A :=
    contMDiffOn_iff_contDiffOn.mp (fS.comp (PS.comp eS (fun _ Y=>Y.2.1.1.1)) (fun _ Y=>Y.2.1.2))
  have GS : ContDiffOn ℝ ∞ G A :=
    contMDiffOn_iff_contDiffOn.mp (fS.comp (ES.comp eS (fun _ Y=>Y.2.2.1.2)) (fun _ Y=>Y.2.2.2))
  have eq : EqOn G F A₀ := fun y Y=>congrArg f (same Y.2).symm
  obtain ⟨J,native,_⟩ := actualS1_genuine_ambient_return_chart_has_invertible_true_native_coordinate_jet
    E ES IS p q x XE XP XQ
  have D := (actualS1_true_thickened_projection_keeps_original_closed_side_first_jet
    G F A₀ A Ao₀ Ao inter_subset_left GS FS eq z zA zC).2
  refine ⟨val,J,?_⟩
  change HasFDerivAt F J.toContinuousLinearMap z
  have N : HasFDerivAt G J.toContinuousLinearMap z := native
  rw [←N.fderiv,D]
  exact ((FS.contDiffAt (Ao.mem_nhds zA)).differentiableAt (by simp)).hasFDerivAt

end
end EMClassification
#print axioms EMClassification.actualS1_smooth_physical_extension_preserves_the_same_closed_return_value_and_native_inverse_jet
