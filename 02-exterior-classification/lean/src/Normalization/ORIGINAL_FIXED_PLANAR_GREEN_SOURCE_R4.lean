import TOD2_NORM_PHYSICAL_TWIST_ON_SAME_PLANAR_SECTION_R6

/-! Actual C30R planar Green source. The ambient chart is
the original physical chart, both potentials use the same
fixed Hodge sign, and the same graph derivative pulls all
three contractions. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold ComplexConjugate
noncomputable section
set_option maxRecDepth 3950
set_option maxHeartbeats 1400000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_fixed_planar_Green_source
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (P : NormPlane→SpaceTimeModel) (x : NormPlane)
    (hx : P x∈(extChartAt STModel p).target) (regP : ContDiffAt ℝ 2 P x)
    (s : ℝ) (hs : s=1∨s= -1) (φ : NormPlane→ℂ) :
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
    let q := normSameSectionTwist (sectionPullOne P w)
    normDiv (fun y=>((q y).2,-(q y).1)) x=
      4*((starRingEnd ℂ) (normTransversePhi₁ φ x)*normTransversePhi₂ φ x).im := by
  intro g V X F G D w A B sameφ
  have physical := H.norm_actual_fixed_sign_twist_as_section_forms p (P x) hx s hs
  exact norm_physical_planar_Maxwell_twist_green_source P w A B φ x regP physical.1 physical.2 sameφ

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_fixed_planar_Green_source

