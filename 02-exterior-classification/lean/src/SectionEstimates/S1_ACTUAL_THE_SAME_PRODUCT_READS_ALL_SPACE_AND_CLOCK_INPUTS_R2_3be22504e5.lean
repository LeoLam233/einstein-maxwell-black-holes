import TOD4_TOD5_S1_ACTUAL_EACH_ACTUAL_FIRST_ATLAS_ROOM_PRODUCES_ONE_LABELLED_SMOOTH_CLOCK_PRODUCT_AND_THE_SAME_PHYSICAL_JET

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Changing the order in which a temporal product is written
does not reverse its true time column or change its full jet.
This is the coordinate adapter between the actual first clock
products and the same original horizon's visible height charts. -/
theorem actualS1_same_true_time_first_product_has_the_same_future_jet_and_full_rank_in_space_first_coordinates
    (E : ℝ×SpaceModel→SpaceTimeModel) (a : ℝ) (y : SpaceModel)
    (S : ∀ᶠ z in 𝓝 (a,y),ContDiffAt ℝ ∞ E z)
    (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (D : HasFDerivAt E L.toContinuousLinearMap (a,y))
    (v : SpaceTimeModel) (V : HasDerivAt (fun t=>E (t,y)) v a) :
    let e (q : SpaceModel×ℝ) := E (q.2,q.1)
    (∀ᶠ z in 𝓝 (y,a),ContDiffAt ℝ ∞ e z) ∧
      Surjective (fderiv ℝ e (y,a)) ∧ fderiv ℝ e (y,a) (0,1)=v := by
  intro e
  let R := ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ
  have r₀ : R (y,a)=(a,y) := rfl
  have RS : Tendsto R (𝓝 (y,a)) (𝓝 (a,y)) := by rw [←r₀]; exact R.continuous.continuousAt.tendsto
  have SM : ∀ᶠ z in 𝓝 (y,a),ContDiffAt ℝ ∞ e z :=
    (RS.eventually S).mono fun z Z=>Z.comp z R.toContinuousLinearMap.contDiff.contDiffAt
  have DF : HasFDerivAt e (L.toContinuousLinearMap.comp R.toContinuousLinearMap) (y,a) :=
    D.comp (y,a) R.toContinuousLinearMap.hasFDerivAt
  have pD : HasDerivAt (fun t : ℝ=>(t,y)) (1,0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a y)
  have E' : HasDerivAt (fun t : ℝ=>E (t,y)) (L (1,0)) a := by
    change HasDerivAt (E∘fun t : ℝ=>(t,y)) (L.toContinuousLinearMap (1,0)) a
    exact D.comp_hasDerivAt a pD
  refine ⟨SM,?_,?_⟩
  · rw [DF.fderiv]
    exact L.surjective.comp R.surjective
  · rw [DF.fderiv]
    exact E'.deriv.symm.trans V.deriv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_true_time_first_product_has_the_same_future_jet_and_full_rank_in_space_first_coordinates

