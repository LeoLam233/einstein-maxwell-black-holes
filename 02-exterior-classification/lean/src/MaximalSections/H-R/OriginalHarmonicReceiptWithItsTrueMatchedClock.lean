import integration_tod3.RestActualOriginalPhysicalEndReceipt

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private def c30rTod5OrbitClockRebase {Q : Type*} (β : Q→ℝ) : (ℝ×Q)≃(ℝ×Q) where
  toFun := fun z=>(z.1-β z.2,z.2)
  invFun := fun z=>(z.1+β z.2,z.2)
  left_inv := fun z=>Prod.ext (sub_add_cancel _ _) rfl
  right_inv := fun z=>Prod.ext (add_sub_cancel_right _ _) rfl

/-- Reuse the original harmonic/ADM, Maxwell and twist receipt with
the genuinely matched global temporal clock of §5. The two stationary
products have the same original orbits; their difference is precisely
the actual orbit-dependent clock height. Where the matched clock is
zero on the native harmonic rest cut, the physical rest cut and all
of its coefficients are retained literally. Thus the old maximal
height and the final transformed height may use one exact product,
without requesting an additional rest-frame or phase normalization. -/
theorem c30rTod5_the_actual_matched_clock_rebases_the_same_original_harmonic_and_stationary_receipt
    (D : RestActualOriginalPhysicalEndReceipt H τ) (T : M→ℝ)
    (Ts : ContMDiffOn STModel RModel ∞ T H.outside)
    (aff : ∀ p : H.actualOutsideOpen,∀ t : ℝ,T (H.flow.eval t p.val)=t+T p.val)
    (R : ℝ)
    (far : ∀ y : SpaceModel,R<‖y‖→
      T (restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
        (restTimeWrittenSlice τ y))=0) :
    ∃ N : RestActualOriginalPhysicalEndReceipt H τ,
      N.a=D.a ∧ N.m=D.m ∧ N.electric=D.electric ∧ N.magnetic=D.magnetic ∧ N.twist=D.twist ∧
      (∀ z,N.A.inverseChart z=D.A.inverseChart z) ∧
      (∀ s q,N.product (s,q)=D.product (s-T (D.product (0,q)).val,q)) ∧
      (∀ s q,T (N.product (s,q)).val=s) ∧
      (∀ p,N.product.symm p=(T p.val,H.actualOrbitProjection p)) := by
  let Q := OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let β : Q→ℝ := fun q=>T (D.product (0,q)).val
  let k := c30rTod5OrbitClockRebase β
  have owner : ContMDiff CutModel STModel ∞ (fun q : Q=>D.product (0,q)) :=
    D.productSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have zero : ContMDiffOn CutModel RModel ∞ β Set.univ :=
    Ts.comp ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp owner).contMDiffOn
      (fun q _=>(D.product (0,q)).property)
  have βS : ContMDiff CutModel RModel ∞ β := contMDiffOn_univ.mp zero
  have sk : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ k :=
    (contMDiff_fst.sub (βS.comp contMDiff_snd)).prodMk contMDiff_snd
  have si : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ k.symm :=
    (contMDiff_fst.add (βS.comp contMDiff_snd)).prodMk contMDiff_snd
  let E := k.trans D.product
  have Eread (s : ℝ) (q : Q) : E (s,q)=D.product (s-β q,q) := rfl
  have toT (s : ℝ) (q : Q) : T (E (s,q)).val=s := by
    rw [Eread,D.flow,aff]
    change s-β q+β q=s
    ring
  have flow (s : ℝ) (q : Q) : (E (s,q)).val=H.flow.eval s (E (0,q)).val := by
    rw [Eread,Eread,D.flow (s-β q) q,D.flow (0-β q) q,←H.flow.add]
    congr 1
    ring
  have or (s : ℝ) (q : Q) : H.actualOrbitProjection (E (s,q))=q := by
    rw [Eread,D.orbit]
  let R' := max D.productRadius R
  have rr : 0<R' := D.productRadiusPos.trans_le (le_max_left _ _)
  let N : RestActualOriginalPhysicalEndReceipt H τ :=
    { D with
      productRadius:=R'
      productRadiusPos:=rr
      product:=E
      productSmooth:=D.productSmooth.comp sk
      productInverseSmooth:=si.comp D.productInverseSmooth
      orbit:=or
      flow:=flow
      simultaneousCut:=by
        intro y hy
        have Hd : D.productRadius<‖y‖ := (le_max_left _ _).trans_lt hy
        have Hr : R<‖y‖ := (le_max_right _ _).trans_lt hy
        obtain ⟨V,hU,hTail,Htrue⟩ := D.simultaneousCut y Hd
        refine ⟨V,hU,hTail,?_⟩
        intro l L
        let q := H.actualTailQuotient l
        change (E (0,q)).val=_
        have z : β q=0 := by
          change T (D.product (0,q)).val=0
          rw [Htrue l L]
          exact far y Hr
        rw [Eread,z,sub_zero]
        exact Htrue l L }
  refine ⟨N,rfl,rfl,rfl,rfl,rfl,(fun _=>rfl),Eread,toT,?_⟩
  intro p
  let z := E.symm p
  have out : E (z.1,z.2)=p := E.apply_symm_apply p
  change z=(T p.val,H.actualOrbitProjection p)
  apply Prod.ext
  · rw [←out,toT]
  · rw [←out,or]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_matched_clock_rebases_the_same_original_harmonic_and_stationary_receipt
