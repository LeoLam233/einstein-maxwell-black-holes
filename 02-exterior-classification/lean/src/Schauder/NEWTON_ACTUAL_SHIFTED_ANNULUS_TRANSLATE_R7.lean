import TOD4_SCHAUDER_NEWTON_ACTUAL_COMPENSATED_SPLIT_R6
import TOD4_SCHAUDER_NEWTON_ACTUAL_SHIFTED_ANNULUS_PRICE_R7
import TOD4_SCHAUDER_NEWTON_ACTUAL_TWO_DOMAINS_SPLIT_R2

/-! The same physical set integrals at two centers. The alternate
constant in the second far annulus cancels in that whole annulus
before the domains are compared, retaining no fake principal values. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_translate_restricted_Integral
    (d : SpaceModel) (S : Set SpaceModel) (mS : MeasurableSet S) (f : SpaceModel→ℝ) :
    (∫ y in ((fun z : SpaceModel=>z+d) ⁻¹' S),f (y+d))=(∫ y in S,f y) := by
  let g := fun y : SpaceModel=>y+d
  have P := measurePreserving_add_right (volume : Measure SpaceModel) d
  have hJ : (fun y=>(g ⁻¹' S).indicator (f ∘ g) y)=(S.indicator f) ∘ g := by
    ext y
    by_cases h : g y∈S
    · exact (indicator_of_mem (show y∈g ⁻¹' S from h) _).trans (indicator_of_mem h _).symm
    · exact (indicator_of_notMem (show y∉g ⁻¹' S from h) _).trans (indicator_of_notMem h _).symm
  change (∫ y in g ⁻¹' S,(f ∘ g) y)=_
  rw [←integral_indicator (mS.preimage P.measurable),hJ,←integral_indicator mS]
  change (∫ y,(S.indicator f) (y+d))=_
  exact integral_add_right_eq_self (μ:=volume) (S.indicator f) d

theorem actualNewton_translate_restricted_integrable
    (d : SpaceModel) (S : Set SpaceModel) (mS : MeasurableSet S) (f : SpaceModel→ℝ)
    (hI : IntegrableOn f S (volume : Measure SpaceModel)) :
    IntegrableOn (fun y=>f (y+d)) ((fun z : SpaceModel=>z+d) ⁻¹' S)
      (volume : Measure SpaceModel) := by
  let g := fun y : SpaceModel=>y+d
  have P := measurePreserving_add_right (volume : Measure SpaceModel) d
  have e : Isometry g := by
    intro x y
    change edist (x+d) (y+d)=edist x y
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub]
  have J : (fun y=>(g ⁻¹' S).indicator (f ∘ g) y)=(S.indicator f) ∘ g := by
    ext y
    by_cases h : g y∈S
    · exact (indicator_of_mem (show y∈g ⁻¹' S from h) _).trans (indicator_of_mem h _).symm
    · exact (indicator_of_notMem (show y∉g ⁻¹' S from h) _).trans (indicator_of_notMem h _).symm
  apply (integrable_indicator_iff (mS.preimage P.measurable)).mp
  change Integrable (fun y=>(g ⁻¹' S).indicator (f ∘ g) y) (volume : Measure SpaceModel)
  rw [J]
  exact (P.integrable_comp_emb e.isClosedEmbedding.measurableEmbedding).mpr
    ((integrable_indicator_iff mS).mpr hI)

theorem actualNewton_shift_two_actual_annuli (d : SpaceModel) (a R : ℝ) :
    ((fun y : SpaceModel=>y+d) ⁻¹' graphNewtonCenteredOpenClosedAnnulus 0 a R)=
      graphNewtonCenteredOpenClosedAnnulus (-d) a R ∧
    ((fun y : SpaceModel=>y+d) ⁻¹' graphNewtonCenteredOpenClosedAnnulus d a R)=
      graphNewtonCenteredOpenClosedAnnulus 0 a R := by
  constructor <;> ext y
  · change (a<‖y+d-(0:SpaceModel)‖ ∧ ‖y+d-(0:SpaceModel)‖≤R)↔_
    simp only [graphNewtonCenteredOpenClosedAnnulus,mem_ofPred_eq,sub_zero,sub_neg_eq_add]
  · change (a<‖y+d-d‖ ∧ ‖y+d-d‖≤R)↔_
    simp only [graphNewtonCenteredOpenClosedAnnulus,mem_ofPred_eq,sub_zero,add_sub_cancel_right]

theorem actualNewton_shifted_far_annulus_change_constant
    (u : SpaceModel→ℝ) (hu : Measurable u) (x d : SpaceModel) (a R B : ℝ)
    (ha : 0<a) (haR : a≤R) (hB : 0≤B) (hU : ∀ y,|u y|≤B) (i j : Ix3) :
    let K := fun y=>graphNewtonHessian y i j
    let S := graphNewtonCenteredOpenClosedAnnulus 0 a R
    let T := graphNewtonCenteredOpenClosedAnnulus (-d) a R
    let G := fun y=>K (y+d)*(u (x-y)-u x)
    IntegrableOn G T (volume : Measure SpaceModel) ∧
      (∫ y in S,K y*(u (x+d-y)-u (x+d)))=(∫ y in T,G y) := by
  intro K S T G
  let L := fun y=>K y*(u (x+d-y)-u (x+d))
  let H := fun y=>K y*(u (x+d)-u x)
  let W := fun y=>K y*(u (x+d-y)-u x)
  have mS : MeasurableSet S := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have L_I : IntegrableOn L S := actualNewton_Hessian_integrable_outer_annulus u hu (x+d) B a R ha hB hU i j
  have Sub : S⊆graphNewtonAnnulus a R := by
    intro y hy
    change a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R at hy
    change a≤‖y‖ ∧ ‖y‖≤R
    rw [sub_zero] at hy
    exact ⟨hy.1.le,hy.2⟩
  have hI : IntegrableOn H S :=
    ((actualNewtonHessian_integrable_annulus a R ha i j).mono_set Sub).mul_const _
  have E : W=(fun y=>L y+H y) := by funext y; dsimp [W,L,H]; ring
  have wI : IntegrableOn W S := E.symm ▸ L_I.add hI
  have e : (fun y=>W (y+d))=G := by
    funext y
    change K (y+d)*(u (x+d-(y+d))-u x)=K (y+d)*(u (x-y)-u x)
    rw [show x+d-(y+d)=x-y by abel]
  have aI := actualNewton_translate_restricted_integrable d S mS W wI
  have aE := actualNewton_translate_restricted_Integral d S mS W
  rw [(actualNewton_shift_two_actual_annuli d a R).1,e] at aI aE
  refine ⟨aI,?_⟩
  rw [aE]
  change (∫ y in S,L y)=_
  rw [E,integral_add L_I hI]
  have hZero : (∫ y in S,H y)=0 := by
    simp only [H,integral_mul_const,actualNewton_Hessian_halfopen_annulus_cancellation a R ha haR i j,
      zero_mul,K,S]
  rw [hZero,add_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_translate_restricted_Integral
#print axioms EMClassification.Tod4.actualNewton_translate_restricted_integrable
#print axioms EMClassification.Tod4.actualNewton_shift_two_actual_annuli
#print axioms EMClassification.Tod4.actualNewton_shifted_far_annulus_change_constant