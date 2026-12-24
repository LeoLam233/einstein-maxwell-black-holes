import TOD4_HORIZONTAL_SHIFTED_FIELD_EXACT_CURVATURE_R3

/-! Match the actual registered Killing covector and the
prescribed horizontal lift in one product chart. This removes
a freestanding primitive-jet/curvature assumption from C30R (mc):
only the real local Maxwell primitive and its genuine normalization
are used. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

def horizontalWrittenClock : HorizontalProduct →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ SpaceModel

def horizontalBasicCovector (ξ : SectionCovector SpaceModel) : SectionCovector HorizontalProduct :=
  fun y => (ξ y.2).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)

def horizontalRegisteredLocalW (D : SpaceModel→ℝ) (wι : SectionCovector SpaceModel) :
    SectionCovector HorizontalProduct :=
  fun y => (1-D y.2) • horizontalWrittenClock + horizontalBasicCovector wι y

def horizontalRegisteredOriginalTime (f : SpaceModel→ℝ) (ξ : SectionCovector SpaceModel) :
    SectionCovector HorizontalProduct :=
  fun y => (-f y.2) • horizontalWrittenClock + horizontalBasicCovector ξ y

def horizontalRegisteredYLower (a : ℝ) (f D : SpaceModel→ℝ)
    (ξ wι : SectionCovector SpaceModel) : SectionCovector HorizontalProduct :=
  fun y => a • (horizontalRegisteredOriginalTime f ξ y -
    (f y.2/D y.2) • horizontalRegisteredLocalW D wι y)

def horizontalRegisteredPrescribedW (f D : SpaceModel→ℝ) (ell : ℝ)
    (ξ : SectionCovector SpaceModel) : SectionCovector SpaceModel :=
  fun q => (-ell*(D q/(1-ell*f q))) • ξ q

def horizontalRegisteredAlpha (a ell : ℝ) (f D : SpaceModel→ℝ)
    (ξ wι : SectionCovector SpaceModel) : SectionCovector SpaceModel :=
  fun q => a⁻¹ • (horizontalRegisteredPrescribedW f D ell ξ q - wι q)

def horizontalRegisteredMass (s ell : ℝ) (f D : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  (1+s)^2*(1-ell*f x)/(2*D x)

theorem horizontalRegistered_physical_primitive_exact
    (a ell s : ℝ) (f D : SpaceModel→ℝ) (ξ wι : SectionCovector SpaceModel)
    (x : HorizontalProduct) (ha : a≠0) (hEll : ell≠0) (hs : 1+s≠0)
    (hD : D x.2≠0) (hq : 1-ell*f x.2≠0) (hA : a^2=1-s^2) (hE : ell=(1-s)/(1+s)) :
    horizontalShiftedPrimitive a ell (D ∘ Prod.snd) (horizontalRegisteredYLower a f D ξ wι)
      (horizontalRegisteredLocalW D wι) horizontalWrittenClock x =
      horizontalTimeForm a (horizontalRegisteredAlpha a ell f D ξ wι)
        (horizontalRegisteredMass s ell f D) x := by
  let q := 1-ell*f x.2
  let m := horizontalRegisteredMass s ell f D x.2
  have hScale : a*q/(2*ell*D x.2)=m/a :=
    horizontalCurvature_primitive_scale a (D x.2) q ell s m ha hD hEll hs hA hE rfl
  have h := horizontalCurvature_physical_primitive_slots (E:=HorizontalProduct)
    a (D x.2) q ell (f x.2) m horizontalWrittenClock (horizontalBasicCovector ξ x)
    (horizontalRegisteredLocalW D wι x) (horizontalBasicCovector wι x)
    (horizontalBasicCovector (horizontalRegisteredPrescribedW f D ell ξ) x)
    (horizontalRegisteredOriginalTime f ξ x) (horizontalRegisteredYLower a f D ξ wι x)
    hD hq hEll ha rfl rfl rfl (by
      apply ContinuousLinearMap.ext
      intro v
      rfl) rfl hScale
  exact h

theorem actualHorizontalRegistered_curvature_matches_field
    (a ell s : ℝ) (f D : SpaceModel→ℝ) (ξ wι : SectionCovector SpaceModel)
    (x : HorizontalProduct) (i j : Ix3) (ha : a≠0) (hEll : ell≠0) (hs : 1+s≠0)
    (hA : a^2=1-s^2) (hE : ell=(1-s)/(1+s))
    (hnz : ∀ᶠ y in 𝓝 x,D y.2≠0 ∧ 1-ell*f y.2≠0)
    (hd : DifferentiableAt ℝ (D ∘ Prod.snd) x)
    (hW : DifferentiableAt ℝ (horizontalRegisteredLocalW D wι) x)
    (hY : DifferentiableAt ℝ (horizontalRegisteredYLower a f D ξ wι) x)
    (hα : DifferentiableAt ℝ (horizontalRegisteredAlpha a ell f D ξ wι) x.2)
    (hm : DifferentiableAt ℝ (horizontalRegisteredMass s ell f D) x.2)
    (Θ : HorizontalProduct →L[ℝ] HorizontalProduct →L[ℝ] ℝ)
    (hΘ : Θ=sectionExteriorAt (horizontalRegisteredLocalW D wι) x)
    (hDslot : Θ (1,0)=fderiv ℝ (D ∘ Prod.snd) x) :
    let α := horizontalRegisteredAlpha a ell f D ξ wι
    let w := horizontalRegisteredLocalW D wι
    let U := horizontalProductLift a (horizontalAlphaSlots α) i x
    let V := horizontalProductLift a (horizontalAlphaSlots α) j x
    (1/2)*sectionExteriorAt (horizontalRegisteredYLower a f D ξ wι) x U V +
      (a/(2*ell*D x.2))*Θ (U+(w x U/D x.2) • (1,0))
        (V+(w x V/D x.2) • (1,0)) =
      -horizontalRegisteredMass s ell f D x.2*
        spatialWrittenCurl (horizontalAlphaSlots α) x.2 i j := by
  let α := horizontalRegisteredAlpha a ell f D ξ wι
  let m := horizontalRegisteredMass s ell f D
  let U := horizontalProductLift a (horizontalAlphaSlots α) i x
  let V := horizontalProductLift a (horizontalAlphaSlots α) j x
  let P := horizontalShiftedPrimitive a ell (D ∘ Prod.snd) (horizontalRegisteredYLower a f D ξ wι)
    (horizontalRegisteredLocalW D wι) horizontalWrittenClock
  have hEq : P =ᶠ[𝓝 x] horizontalTimeForm a α m := hnz.mono (fun y hy =>
    horizontalRegistered_physical_primitive_exact a ell s f D ξ wι y ha hEll hs hy.1 hy.2 hA hE)
  have hQ := actualHorizontalShifted_exterior a ell (D ∘ Prod.snd)
    (horizontalRegisteredYLower a f D ξ wι) (horizontalRegisteredLocalW D wι)
    horizontalWrittenClock x U V (1,0) Θ hd hW hY hnz.self_of_nhds.1 hEll hΘ hDslot
  have hRead : sectionExteriorAt P x U V = -m x.2*spatialWrittenCurl (horizontalAlphaSlots α) x.2 i j := by
    unfold sectionExteriorAt
    rw [hEq.fderiv_eq]
    simp only [sub_apply,ContinuousLinearMap.flip_apply]
    exact actualHorizontalCurvature_reads_exterior_timeForm a α m x i j ha hα hm
  exact hQ.symm.trans hRead

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalRegistered_physical_primitive_exact
#print axioms EMClassification.Tod4.actualHorizontalRegistered_curvature_matches_field