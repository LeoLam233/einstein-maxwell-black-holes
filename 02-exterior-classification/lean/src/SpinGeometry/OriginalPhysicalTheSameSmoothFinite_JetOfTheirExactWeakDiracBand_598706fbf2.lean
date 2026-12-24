import C30RSeatSpin.OriginalPhysicalTheAlreadyWrittenGenuineReflectingCollarPaysItsOwnContinuousNormalJetThroughoutTheClosedInwardBand

/-! A real smooth signed collar does not need another family of
continuous inward first-jet witnesses. Use the original inverse
angular charts and the actual stored spatial charts at its own points. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Topology SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M Ω Y : Type*} [TopologicalSpace M] [TopologicalSpace Ω]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ChartedSpace SpaceModel M] [ChartedSpace Y Ω]

set_option maxHeartbeats 8500000 in
theorem the_actual_smooth_reflecting_collar_on_its_original_angular_atlas_pays_its_whole_native_weak_Dirac_band_continuity_and_radial_jet
    (A : ActualSpatialMetricAtlas M) (ι : Ω×ℝ→M) (D : Set (Ω×ℝ)) (openD : IsOpen D)
    (full : (univ : Set Ω) ×ˢ Icc (0:ℝ) 2⊆D)
    (native : ContMDiffOn ((𝓘(ℝ,Y)).prod RModel) CutModel ∞ ι D)
    (realCharts : ∀p,ContMDiffOn CutModel (𝓘(ℝ,SpaceModel)) ∞ (A.chart p) (A.chart p).source)
    (e : Ω→OpenPartialHomeomorph Ω Y) (centre : ∀a,a∈(e a).source)
    (inverse : ∀a,ContMDiffOn (𝓘(ℝ,Y)) (𝓘(ℝ,Y)) ∞ (e a).symm (e a).target) :
    let Q := (univ : Set Ω) ×ˢ Icc (0:ℝ) 2
    ContinuousOn ι Q ∧
    ∀q∈Q,let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
        ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2 := by
  intro Q
  refine ⟨native.continuousOn.mono full,?_⟩
  apply the_original_fixed_collars_pay_the_exact_radial_jet_hypothesis_of_the_true_two_order_weak_Dirac_law
    (Y:=Y) A ι
  intro q hq p
  let a := q.1
  let k := e a
  let j : Y×ℝ→Ω×ℝ := fun z=>(k.symm z.1,z.2)
  let z₀ := (k q.1,q.2)
  let V₀ : Set (Y×ℝ) := k.target ×ˢ univ
  have aS : q.1∈k.source := centre a
  have zV : z₀∈V₀ := ⟨k.map_source aS,mem_univ _⟩
  have jq : j z₀=q := by
    change (k.symm (k q.1),q.2)=q
    rw [k.left_inv aS]
  have fst' : ContMDiff (𝓘(ℝ,Y×ℝ)) (𝓘(ℝ,Y)) ∞ (Prod.fst : Y×ℝ→Y) :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have snd' : ContMDiff (𝓘(ℝ,Y×ℝ)) RModel ∞ (Prod.snd : Y×ℝ→ℝ) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have jS : ContMDiffOn (𝓘(ℝ,Y×ℝ)) ((𝓘(ℝ,Y)).prod RModel) ∞ j V₀ :=
    ((inverse a).comp fst'.contMDiffOn (fun z hz=>hz.1)).prodMk snd'.contMDiffOn
  let V₁ := V₀∩j ⁻¹' D
  have v₁o : IsOpen V₁ := jS.continuousOn.isOpen_inter_preimage (k.open_target.prod isOpen_univ) openD
  have z₁ : z₀∈V₁ := ⟨zV,by change j z₀∈D;rw [jq];exact full hq⟩
  have ijS : ContMDiffOn (𝓘(ℝ,Y×ℝ)) CutModel ∞ (ι ∘ j) V₁ :=
    native.comp (jS.mono (fun _ h=>h.1)) (fun _ h=>h.2)
  let V := V₁∩(ι ∘ j) ⁻¹' (A.chart p).source
  have vo : IsOpen V := ijS.continuousOn.isOpen_inter_preimage v₁o (A.chart p).open_source
  have hz : z₀∈V := ⟨z₁,by change ι (j z₀)∈(A.chart p).source;rw [jq];exact A.memSource p⟩
  have W : ContDiffOn ℝ ∞ (fun z=>A.chart p (ι (k.symm z.1,z.2))) V :=
    contMDiffOn_iff_contDiffOn.mp ((realCharts p).comp (ijS.mono (fun _ h=>h.1)) (fun _ h=>h.2))
  exact ⟨k,V,aS,vo,hz,W,fun z h=>h.2⟩

#print axioms the_actual_smooth_reflecting_collar_on_its_original_angular_atlas_pays_its_whole_native_weak_Dirac_band_continuity_and_radial_jet
end
end EMClassification.Tod3.SpinEnd
