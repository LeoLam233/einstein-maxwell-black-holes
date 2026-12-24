import TOD2_FORWARD_KN_ACTUAL_THE_RAW_SPACELIKE_MAXIMAL_ERNST_ROOM_FILLS_THE_NATIVE_POINTWISE_GAUSS_AND_PAIRED_DIRAC_BOOK_OF_THE_REAL_GLOBAL_METRIC_AND_CURRENTS_WITH_REGISTERED_FIELD_GERMS_M146
import integration_tod3.SpinActualOneSidedTrueCompactSequence
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
variable {Q:Type*} [TopologicalSpace Q] {C:ActualSpatialMetricAtlas Q}

def knActualTheWholeUnreflectedSpinGeometryOfTheNativeOriginalSection
    (E Z:RestActualSpatialDivergenceField C) (p n:Q→ℝ)
    (book:∀x:Q,KnActualPairedDiracSectionPoint (C.metric x (C.chart x x))
      (E.vector x (C.chart x x)).ofLp (Z.vector x (C.chart x x)).ofLp (E.divergence x) (Z.divergence x)
      (actualNativeFullScalarCurvature (C.metric x) (C.chart x x)) (p x) (n x)):
    ActualUnreflectedPhysicalPairedGeometry (fun x=>(4/5:ℝ)*(n x/(p x+2)))
      (fun x=>actualNativeFullScalarCurvature (C.metric x) (C.chart x x)) E Z where
  S:=fun x=>(book x).S
  fE:=fun x=>(book x).Ef
  X:=fun x=>(book x).X
  db:=fun x=>(book x).db
  b:=fun x=>(book x).b
  divE:=fun x=>(book x).divE
  divc:=fun x=>(book x).divc
  sigma:=fun _=>1
  sign:=fun _=>Or.inl rfl
  threshold:=by
    intro x
    simp only [ActualPairSlot.t,ActualPairSlot.σ,ActualPairSlot.δ,(book x).oldLapse,(book x).oldPotential,div_eq_mul_inv]
  curvature:=fun _=>rfl
  electric:=fun x=>(book x).electric
  rotation:=fun x=>(book x).rotation
  mix:=fun x=>(book x).mix
  dbExact:=fun x=>(book x).dbExact
  divExact:=fun x=>(book x).divExact
  divCurvatureZero:=fun x=>(book x).divCurvatureZero
  electricStarDiv:=fun x=>(book x).electricStarDiv
  GaussSame:=fun x=>(book x).gauss

theorem kn_actual_the_one_original_unreflected_Dirac_geometry_retains_its_actual_mass_potential_lapse_and_the_full_symmetric_trace_free_Killing_second_fundamental_form_before_any_spin_rigidity
    (E Z:RestActualSpatialDivergenceField C) (p n:Q→ℝ)
    (book:∀x:Q,KnActualPairedDiracSectionPoint (C.metric x (C.chart x x))
      (E.vector x (C.chart x x)).ofLp (Z.vector x (C.chart x x)).ofLp (E.divergence x) (Z.divergence x)
      (actualNativeFullScalarCurvature (C.metric x) (C.chart x x)) (p x) (n x)):
    let G:=knActualTheWholeUnreflectedSpinGeometryOfTheNativeOriginalSection E Z p n book
    let K:=fun x=>(book x).K
    (∀x,(G.S x).p=p x ∧ (G.S x).n=n x ∧ G.sigma x=1) ∧
      (∀x i j,K x i j=K x j i) ∧ (∀x,(∑i:Ix3,K x i i)=0) ∧ ∀x,matrixSq (K x)=(G.S x).K₂:=by
  exact ⟨fun x=>⟨(book x).oldPotential,(book x).oldLapse,rfl⟩,fun x=>(book x).Ksym,fun x=>(book x).Ktrace,fun x=>(book x).Ksq⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.knActualTheWholeUnreflectedSpinGeometryOfTheNativeOriginalSection
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_original_unreflected_Dirac_geometry_retains_its_actual_mass_potential_lapse_and_the_full_symmetric_trace_free_Killing_second_fundamental_form_before_any_spin_rigidity
