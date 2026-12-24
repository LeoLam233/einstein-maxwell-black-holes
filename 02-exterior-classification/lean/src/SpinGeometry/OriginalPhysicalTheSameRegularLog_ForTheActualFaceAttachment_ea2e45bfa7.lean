import C30RSeatSpin.OriginalPhysicalTheSameActualFiniteMeridianGivesARegularLogCollarCofinalWithItsOriginalNormalizedEnd
import C30RSeatSpin.OriginalPhysicalTheSameAttachedFiniteFacesGiveTheTrueSignedHeightAndTheLiteralOriginalOrbitOnItsPositiveHalfR2

/-! The genuine regular logarithmic coordinate and the positive coordinate
of the finite face are two readings of one product. Construct the product
required by the actual attachment without choosing another angular or
radial registry. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

private def finiteLogCoordinateInItsTruePositiveRadius (b:ℝ) :
    Ioi b ≃ₜ Ioo (0:ℝ) (Real.exp (-b)) where
  toFun s:=⟨Real.exp (-s.val),Real.exp_pos _,Real.exp_lt_exp.mpr (neg_lt_neg s.property)⟩
  invFun r:=⟨-Real.log r.val,by
    change b < -Real.log r.val
    have h := (Real.log_lt_iff_lt_exp r.property.1).mpr r.property.2
    linarith only [h]⟩
  left_inv s:=Subtype.ext (by change -Real.log (Real.exp (-s.val))=s.val; rw [Real.log_exp,neg_neg])
  right_inv r:=Subtype.ext (by change Real.exp (- -Real.log r.val)=r.val; rw [neg_neg,Real.exp_log r.property.1])
  continuous_toFun:=(Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _
  continuous_invFun:=by
    have c : Continuous (fun r:Ioo (0:ℝ) (Real.exp (-b))=>Real.log r.val) :=
      continuous_iff_continuousAt.2 (fun r=>
        (Real.continuousAt_log (ne_of_gt r.property.1)).comp continuous_subtype_val.continuousAt)
    exact c.neg.subtype_mk _

def actualSpinFiniteRegularHalfProductOfItsOwnLogarithmicCollar
    {Q C:Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (W:ActualTopologicalProductCollar Q C) :
    W.U≃ₜ C×Ioo (0:ℝ) (Real.exp (-W.lower)) :=
  W.coordinates.trans ((Homeomorph.refl C).prodCongr (finiteLogCoordinateInItsTruePositiveRadius W.lower))

theorem the_same_regular_logarithmic_collar_supplies_the_exact_positive_half_product_and_its_closed_physical_levels
    {Q C:Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (W:ActualTopologicalProductCollar Q C) :
    let L:=Real.exp (-W.lower)
    let V:=actualSpinFiniteRegularHalfProductOfItsOwnLogarithmicCollar W
    (∀q:W.U,(V q).1=(W.coordinates q).1 ∧ (V q).2.val=Real.exp (-(W.coordinates q).2.val)) ∧
    ∀ r : ℝ, 0 < r → r < L →
      IsClosed {q : Q | ∃ h : q ∈ W.U, (V ⟨q,h⟩).2.val ≤ r} := by
  intro L V
  refine ⟨fun _=>⟨rfl,rfl⟩,?_⟩
  intro r rp rL
  have big : W.lower < -Real.log r := by
    have o:Real.log r < -W.lower := (Real.log_lt_iff_lt_exp rp).mpr rL
    linarith only [o]
  have cc := W.closedTail (-Real.log r) big
  convert cc using 1
  ext q
  constructor
  · rintro ⟨hq,hr⟩
    have t : Real.exp (-(W.coordinates ⟨q,hq⟩).2.val)≤Real.exp (Real.log r) := by
      rw [Real.exp_log rp]
      exact hr
    have l := Real.exp_le_exp.mp t
    exact ⟨hq,by linarith only [l]⟩
  · rintro ⟨hq,h⟩
    refine ⟨hq,?_⟩
    change Real.exp (-(W.coordinates ⟨q,hq⟩).2.val)≤r
    rw [←Real.exp_log rp]
    apply Real.exp_le_exp.mpr
    linarith only [h]

#print axioms the_same_regular_logarithmic_collar_supplies_the_exact_positive_half_product_and_its_closed_physical_levels
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
