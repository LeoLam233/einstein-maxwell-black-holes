import TOD2_NORM_ORIGINAL_FIXED_PLANAR_GREEN_SOURCE_R4

/-! The actual fixed-sign dω identity in the non-horizontal
slot. The same lifted section supplies ω, F, ⋆F and Φ; this
is the input to the transverse D estimate, not a second gauge. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold ComplexConjugate
noncomputable section
set_option maxRecDepth 4020
set_option maxHeartbeats 1800000

abbrev NormTransverseCylinder := ℝ × NormPlane

def normTransverseVerticalDirection : NormTransverseCylinder := (1,0)
def normTransverseHorizDirection (a : Fin 2) : NormTransverseCylinder :=
  (0,Fin.cases (1,0) (fun _=>(0,1)) a)

theorem norm_sectionExterior_reads_slot_partials
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : SectionCovector E) (x u v : E) (hw : DifferentiableAt ℝ w x) :
    sectionExteriorAt w x u v =
      fderiv ℝ (fun y=>w y v) x u-fderiv ℝ (fun y=>w y u) x v := by
  have read (a b : E) : fderiv ℝ w x a b=fderiv ℝ (fun y=>w y b) x a := by
    have f := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hw.hasFDerivAt
    exact (congrArg (fun q:E→L[ℝ]ℝ=>q a) f.fderiv).symm
  change fderiv ℝ w x u v-fderiv ℝ w x v u=_
  rw [read u v,read v u]

theorem norm_same_section_Maxwell_twist_mixed_source
    (P : NormTransverseCylinder→SpaceTimeModel) (w A B : SectionCovector SpaceTimeModel)
    (φ : NormTransverseCylinder→ℂ) (x : NormTransverseCylinder)
    (regP : ContDiffAt ℝ 2 P x) (regW : DifferentiableAt ℝ w (P x)) (a : Fin 2)
    (em : ∀u v,sectionExteriorAt w (P x) u v=
      4*(A (P x) u*B (P x) v-A (P x) v*B (P x) u))
    (pot : ∀u,fderiv ℝ φ x u=
      (A (P x) (fderiv ℝ P x u):ℂ)+Complex.I*(B (P x) (fderiv ℝ P x u):ℂ)) :
    let W := sectionPullOne P w
    let e := normTransverseVerticalDirection
    let u := normTransverseHorizDirection a
    fderiv ℝ (fun y=>W y u) x e-fderiv ℝ (fun y=>W y e) x u=
      4*((starRingEnd ℂ) (fderiv ℝ φ x e)*fderiv ℝ φ x u).im := by
  intro W e u
  have dp : DifferentiableAt ℝ P x := regP.differentiableAt (by decide)
  have dP := (regP.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dW : DifferentiableAt ℝ W x := (regW.comp x dp).clm_comp dP
  rw [←norm_sectionExterior_reads_slot_partials W x e u dW,sectionExteriorOne_pull P w x e u regP regW,
    em,pot e,pot u]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,mul_zero,
    sub_zero,one_mul,zero_add]
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_fixed_transverse_mixed_source
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (P : NormTransverseCylinder→SpaceTimeModel) (x : NormTransverseCylinder)
    (hx : P x∈(extChartAt STModel p).target) (regP : ContDiffAt ℝ 2 P x)
    (s : ℝ) (hs : s=1∨s= -1) (φ : NormTransverseCylinder→ℂ) (a : Fin 2) :
    let g := coordTensor H.g p
    let V := writtenGenerator H.flow p
    let X := fun y a=>V y a
    let F := coordTensor H.F p
    let G := writtenFixedHodge g F s
    let D := writtenFixedHodge g (writtenKillingTwo g V) s
    let w := normCoordSectionForm (contractTwo X D)
    let A := normCoordSectionForm (contractTwo X F)
    let B := normCoordSectionForm (contractTwo X G)
    (∀u,fderiv ℝ φ x u=
        (A (P x) (fderiv ℝ P x u):ℂ)+Complex.I*(B (P x) (fderiv ℝ P x u):ℂ)) →
    let W := sectionPullOne P w
    let e := normTransverseVerticalDirection
    let u := normTransverseHorizDirection a
    fderiv ℝ (fun y=>W y u) x e-fderiv ℝ (fun y=>W y e) x u=
      4*((starRingEnd ℂ) (fderiv ℝ φ x e)*fderiv ℝ φ x u).im := by
  intro g V X F G D w A B sameφ
  have physical := H.norm_actual_fixed_sign_twist_as_section_forms p (P x) hx s hs
  exact norm_same_section_Maxwell_twist_mixed_source P w A B φ x regP physical.1 a physical.2 sameφ

end
end EMClassification
#print axioms EMClassification.norm_sectionExterior_reads_slot_partials
#print axioms EMClassification.ClassificationInput.norm_actual_fixed_transverse_mixed_source

