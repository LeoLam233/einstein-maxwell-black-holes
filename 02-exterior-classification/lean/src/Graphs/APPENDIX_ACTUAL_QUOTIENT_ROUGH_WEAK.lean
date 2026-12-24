import TOD4_GRAPH_APPENDIX_ACTUAL_ROUGH_WEAK_TRANSLATION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_QUOTIENT_SIX_LOADS_R2
/-! The actual inhomogeneous equation of the same physical
Lipschitz graph quotient, tested by all original compact rough
tests on the common box. No smoothness of the graph is inserted. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_true_quotient_rough_weak
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (hh : h≠0)
    (U W : Set SpaceModel)
    (hDom : W⊆U) (hShift : ∀ x∈W,x+h • e∈U)
    (hJet : ∀ᵐ x ∂(volume : Measure SpaceModel),x∈W →
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ u (x+h • e) ∧
      (∀ i t,t∈Icc (0:ℝ) 1→DifferentiableAt ℝ (F i) (actualGraphOriginalChord u e h x t)) ∧
      (∀ i,ContinuousOn (fun t=>fderiv ℝ (F i) (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1)) ∧
      (∀ t,t∈Icc (0:ℝ) 1→DifferentiableAt ℝ G (actualGraphOriginalChord u e h x t)) ∧
      ContinuousOn (fun t=>fderiv ℝ G (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1))
    (weq : ∀ φ : SpaceModel→ℝ,∀ L : NNReal,LipschitzWith L φ → tsupport φ⊆U →
      let Wφ := stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) φ
      Integrable Wφ volume ∧ (∫ x,Wφ x)=0) :
    let w := actualGraphDifferenceQuotient u e h
    let a := fun i=>actualGraphChordAverage (F i) u e h
    let g := actualGraphChordAverage G u e h
    let A := fun y i j=>a i (0,0,endUnitAxis j) y
    let P := fun y i=>a i (e,0,0) y+w y*a i (0,1,0) y
    let c := fun y i=>g (0,0,endUnitAxis i) y
    let Q := fun y=>g (e,0,0) y+w y*g (0,1,0) y
    ∀ φ : SpaceModel→ℝ,∀ L : NNReal,LipschitzWith L φ → tsupport φ⊆W →
      (∫ x,actualGraphInhomogeneousIntegrand A P c Q w φ x)=0 := by
  intro w a g A P c Q φ L hp hSupp
  let b := h • e
  let FT := fun x i=>F i (actualGraphFullJetDisplay u x)
  let GT := fun x=>G (actualGraphFullJetDisplay u x)
  have h₀ := weq φ L hp (hSupp.trans hDom)
  have hSuppTr : tsupport (stationaryGraphTranslatedTest b φ)⊆U := by
    intro y hy
    have x : -b+y∈W := hSupp (actualGraph_translated_rough_test_support b φ hy)
    have z := hShift _ x
    change -b+y+b∈U at z
    rwa [show -b+y+b=y by abel] at z
  have h₁ := weq (stationaryGraphTranslatedTest b φ) L
    (actualGraph_translated_rough_test_lipschitz b φ L hp) hSuppTr
  have hx := actualGraph_rough_test_difference_quotient FT GT φ b h L hp h₀ h₁
  have H : (fun x=>actualGraphInhomogeneousIntegrand A P c Q w φ x)=ᵐ[volume]
      fun x=>stationaryGraphWeakIntegrand (fun y i=>(FT (b+y) i-FT y i)/h)
        (fun y=>(GT (b+y)-GT y)/h) φ x := by
    filter_upwards [hJet] with x hx'
    by_cases ha : x∈W
    · obtain ⟨u₀,u₁,fD,fC,gD,gC⟩ := hx' ha
      have E := (actualGraph_quotient_inhomogeneous_reads F G u x e h hh u₀ u₁ fD fC gD gC φ).symm
      simpa only [FT,GT,b,add_comm (h • e)] using E
    · have z : φ x=0 := image_eq_zero_of_notMem_tsupport (fun q=>ha (hSupp q))
      have d : fderiv ℝ φ x=0 := image_eq_zero_of_notMem_tsupport
        (fun q=>ha (hSupp (tsupport_fderiv_subset ℝ q)))
      simp only [actualGraphInhomogeneousIntegrand,stationaryGraphWeakIntegrand,z,d,_root_.zero_apply,
        mul_zero,Finset.sum_const_zero,add_zero]
  rw [integral_congr_ae H]
  exact hx

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_quotient_rough_weak
