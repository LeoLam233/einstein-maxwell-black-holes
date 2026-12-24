import integration_tod3.StationaryActualAngleOperands
import integration_tod3.StationaryPhysicalThetaReality
import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6

/-! The two original Maxwell eigenspaces are genuinely physical
in the written chart. This supplies the exact opposite-wedge
vanishing consumed by the closed-field rank transform, and
allows reading a complex closure back from its two real Maxwell
equations on that same new metric. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section

def IsWrittenSelfDual (g : Cov2) (P : SpaceTimeModel→Two) (x : SpaceTimeModel) : Prop :=
  hodgeTwo g (readRealTwo P) x=readImagTwo P x ∧
    hodgeTwo g (readImagTwo P) x= -readRealTwo P x

theorem actual_writtenSelfDual_complex_scale (g : Cov2) (P : SpaceTimeModel→Two)
    (q : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (hP : IsWrittenSelfDual g P x) :
    IsWrittenSelfDual g (fun y=>scaleForm (q y) (P y)) x := by
  refine ⟨actual_point_Hodge_after_complex_scaling g P q x hP.1 hP.2,?_⟩
  ext i j
  have hm (a b : Ix) :
      readImagTwo (fun y=>scaleForm (q y) (P y)) x a b=
        (q x).im*readRealTwo P x a b+(q x).re*readImagTwo P x a b := by
    unfold readRealTwo readImagTwo scaleForm
    rw [Complex.mul_im]
    ring
  rw [actual_Hodge_point_linearity g (readRealTwo P) (readImagTwo P) x _ _ _ hm,hP.1,hP.2]
  change (q x).im*(P x i j).im+(q x).re*(-(P x i j).re)= -((q x*P x i j).re)
  rw [Complex.mul_re]
  ring

theorem actual_writtenSelfDual_add (g : Cov2) (P Q : SpaceTimeModel→Two)
    (x : SpaceTimeModel) (hP : IsWrittenSelfDual g P x) (hQ : IsWrittenSelfDual g Q x) :
    IsWrittenSelfDual g (fun y=>addForms (P y) (Q y)) x := by
  have e₁ (a b : Ix) :
      readRealTwo (fun y=>addForms (P y) (Q y)) x a b=
      1*readRealTwo P x a b+1*readRealTwo Q x a b := by
    simp only [readRealTwo,addForms,Complex.add_re,one_mul]
  have e₂ (a b : Ix) :
      readImagTwo (fun y=>addForms (P y) (Q y)) x a b=
      1*readImagTwo P x a b+1*readImagTwo Q x a b := by
    simp only [readImagTwo,addForms,Complex.add_im,one_mul]
  constructor
  · ext i j
    rw [actual_Hodge_point_linearity g _ _ x _ 1 1 e₁ i j,hP.1,hQ.1]
    exact (e₂ i j).symm
  · ext i j
    rw [actual_Hodge_point_linearity g _ _ x _ 1 1 e₂ i j,hP.2,hQ.2]
    simp only [e₁,Matrix.neg_apply]
    ring

theorem actual_writtenSelfDual_subtract_field (g : Cov2) (L C : SpaceTimeModel→Two)
    (p : SpaceTimeModel→ℂ) (x : SpaceTimeModel)
    (hL : IsWrittenSelfDual g L x) (hC : IsWrittenSelfDual g C x) :
    IsWrittenSelfDual g (fun y=>subtractComplexField (L y) (C y) (p y)) x := by
  have he : (fun y=>subtractComplexField (L y) (C y) (p y))=
      (fun y=>addForms (L y) (scaleForm (-p y) (C y))) := by
    funext y i j
    unfold subtractComplexField addForms scaleForm
    ring
  rw [he]
  exact actual_writtenSelfDual_add g L _ x hL
    (actual_writtenSelfDual_complex_scale g C (fun y=> -p y) x hC)

theorem actual_writtenHodge_as_physicalPoint
    (g : Cov2) (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hP : hodgeTwo g (readRealTwo P) x=readImagTwo P x) :
    physicalPointDual (g x) (complexReMatrix (P x)) 1=complexImMatrix (P x) := by
  have er : complexReMatrix (P x)=readRealTwo P x := rfl
  have ei : complexImMatrix (P x)=readImagTwo P x := rfl
  rw [er,ei]
  ext i j
  rw [physicalPointDual_eq_coord g (readRealTwo P) x 1 i j,one_mul,hP]

theorem actual_written_opposite_wedge
    (g : Cov2) (C Z : SpaceTimeModel→Two) (x : SpaceTimeModel) (J : R4)
    (hJ : IsUnit J.det) (hMet : g x=J.transpose*ηLorentzFour*J)
    (hCs : skew (C x)) (hZs : skew (Z x))
    (hCd : hodgeTwo g (readRealTwo C) x=readImagTwo C x)
    (hZd : hodgeTwo g (readRealTwo Z) x=readImagTwo Z x) :
    wedge22 (conjugateTwo (C x)) (Z x)=0 := by
  have sk (P : Two) (hP : skew P) (i j : Ix) :
      complexReMatrix P i j= -(complexReMatrix P j i) := by
    simpa only [complexReMatrix,Matrix.of_apply,Complex.neg_re] using congrArg Complex.re (hP i j)
  have h := physicalOppositeWedge_from_frame (g x) (complexReMatrix (C x)) (complexImMatrix (C x))
    (complexReMatrix (Z x)) (complexImMatrix (Z x)) J 1 (Or.inl rfl) hJ hMet
    (sk (C x) hCs) (sk (Z x) hZs) (actual_writtenHodge_as_physicalPoint g C x hCd)
    (actual_writtenHodge_as_physicalPoint g Z x hZd)
  rw [actual_complexPhysicalPair_components,actual_complexPhysicalPair_components] at h
  exact h

theorem actual_complex_closed_of_Maxwell_dual
    (g : Cov2) (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (reg : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x)
    (dual : ∀ᶠ y in 𝓝 x,hodgeTwo g (readRealTwo P) y=readImagTwo P y)
    (hF : ∀ i j k,exteriorDerivative (readRealTwo P) x i j k=0)
    (hG : ∀ i j k,exteriorDerivative (hodgeTwo g (readRealTwo P)) x i j k=0) :
    dTwo (dChartTwo P x)=0 := by
  have hd (i j k : Ix) : chartPartial (fun y=>hodgeTwo g (readRealTwo P) y i j) x k=
      chartPartial (fun y=>readImagTwo P y i j) x k := by
    have e : (fun y=>hodgeTwo g (readRealTwo P) y i j)=ᶠ[𝓝 x] (fun y=>readImagTwo P y i j) :=
      dual.mono (fun _ hy=>congrArg (fun M : R4=>M i j) hy)
    unfold chartPartial
    rw [e.fderiv_eq]
  funext i j k
  apply Complex.ext
  · have h := hF i j k
    unfold exteriorDerivative readRealTwo at h
    rw [actual_re_chartPartial _ x i (reg j k),actual_re_chartPartial _ x j (reg k i),
      actual_re_chartPartial _ x k (reg i j)] at h
    simpa only [dTwo,dChartTwo,Complex.add_re,Pi.zero_apply,Complex.zero_re] using h
  · have h := hG i j k
    unfold exteriorDerivative at h
    rw [hd,hd,hd] at h
    unfold readImagTwo at h
    rw [actual_im_chartPartial _ x i (reg j k),actual_im_chartPartial _ x j (reg k i),
      actual_im_chartPartial _ x k (reg i j)] at h
    simpa only [dTwo,dChartTwo,Complex.add_im,Pi.zero_apply,Complex.zero_im] using h

#print axioms actual_writtenSelfDual_subtract_field
#print axioms actual_written_opposite_wedge
#print axioms actual_complex_closed_of_Maxwell_dual
end
end EMClassification.Tod3.StationaryTransform

