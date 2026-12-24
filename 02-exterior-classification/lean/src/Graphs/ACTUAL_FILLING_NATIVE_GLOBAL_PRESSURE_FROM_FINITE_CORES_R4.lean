import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CURRENT_COVARIANCE_R3
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_GLOBAL_NATIVE_SPACE_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5

/-! Pressure is a true stationary scalar before making any
timelike assumption. Thus positivity on a finite physical core
cover is positivity in every actual writing, not a new premise. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix Metric
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_true_written_pressure_covariance_without_sign
    (J : Matrix Ix3 Ix3 ℝ) (G H : Cov2) (p q : GraphSlopeField) (x y : SpaceTimeModel)
    (jU : IsUnit J.det) (gU : IsUnit (G x).det)
    (gS : ((G x)⁻¹).transpose=(G x)⁻¹) (hS : ((H y)⁻¹).transpose=(H y)⁻¹)
    (chg : H y=(actualFillingStationaryBlock J).transpose*(G x)*actualFillingStationaryBlock J)
    (cov : q y=J.transpose.mulVec (p x)) :
    stationaryGraphPressure H q y=stationaryGraphPressure G p x := by
  let T := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let a := actualFillingTimeGraphConormal (p x)
  let c := actualFillingTimeGraphConormal (q y)
  have tk : T*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ jU,actualFilling_stationary_block_one]
  have f : c=T.transpose.mulVec a := by
    unfold c
    rw [cov]
    exact (actualFilling_stationary_block_conormal_pull_same J (p x)).symm
  have F : (H y)⁻¹=K*(G x)⁻¹*K.transpose := by
    rw [chg]
    exact actualFilling_stationary_written_inverse_pull J (G x) jU gU
  calc
    _= -(c ⬝ᵥ (H y)⁻¹.mulVec c) := actualFilling_true_pressure_same_full_conormal_quadratic H q y hS
    _= -(a ⬝ᵥ (G x)⁻¹.mulVec a) := by
      rw [f,F]
      exact (actualFilling_stationary_norm_pressure_transport T K (G x)⁻¹ a tk).2
    _=_ := (actualFilling_true_pressure_same_full_conormal_quadratic G p x gS).symm

variable {B ι : Type*} [TopologicalSpace B]

theorem actualFilling_global_pressure_positive_from_same_finite_cover
    (A : ActualSpatialMetricAtlas B) (T : ActualFillingHolderAtlas B ι)
    (k : ι→B) (kR : ∀ i,T.chart i=A.chart (k i))
    (G : B→Cov2) (r : B→SpaceModel→SpaceTimeModel) (p : B→GraphSlopeField)
    (det : ∀ a x,x∈(A.chart a).target→(G a (r a x)).det<0)
    (sym : ∀ a x,x∈(A.chart a).target→((G a (r a x))⁻¹).transpose=(G a (r a x))⁻¹)
    (chg : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      let y := A.chart s x
      let z := A.chart t x
      let J := actualSpatialJacobian (A.transition s t) y
      let C := actualFillingStationaryBlock J
      G s (r s y)=C.transpose*(G t (r t z))*C)
    (cov : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      let J := actualSpatialJacobian (A.transition s t) (A.chart s x)
      p s (r s (A.chart s x))=J.transpose.mulVec (p t (r t (A.chart t x))))
    (h : ∀ i x,x∈interior (T.core i)→0<stationaryGraphPressure (G (k i)) (p (k i)) (r (k i) x)) :
    ∀ b y,y∈(A.chart b).target→0<stationaryGraphPressure (G b) (p b) (r b y) := by
  intro b y Y
  let x := (A.chart b).symm y
  obtain ⟨i,ix,iy⟩ := T.cover x
  let c := k i
  let z := A.chart c x
  have Z : z∈interior (T.core i) := by
    rw [kR i] at iy
    exact iy
  have YR : A.chart b x=y := (A.chart b).right_inv Y
  have Xb : x∈(A.chart b).source := (A.chart b).map_target Y
  have Xc : x∈(A.chart c).source := by rwa [kR i] at ix
  have zz : z∈(A.chart c).target := (A.chart c).map_source Xc
  let J := actualSpatialJacobian (A.transition b c) y
  have gR : G b (r b y)=(actualFillingStationaryBlock J).transpose*(G c (r c z))*actualFillingStationaryBlock J := by
    have L := chg b c x ⟨Xb,Xc⟩
    change G b (r b (A.chart b x))=_ at L
    rwa [YR] at L
  have pR : p b (r b y)=J.transpose.mulVec (p c (r c z)) := by
    have L := cov b c x ⟨Xb,Xc⟩
    change p b (r b (A.chart b x))=(actualSpatialJacobian (A.transition b c) (A.chart b x)).transpose.mulVec (p c (r c z)) at L
    rwa [YR] at L
  have J₀ : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro Jz
    have D := det b y Y
    rw [gR,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      actualFilling_stationary_block_determinant,Jz,zero_mul,zero_mul] at D
    exact (lt_irrefl _ D)
  rw [actualFilling_true_written_pressure_covariance_without_sign J (G c) (G b) (p c) (p b)
    (r c z) (r b y) J₀ (isUnit_iff_ne_zero.mpr (det c z zz).ne) (sym c z zz) (sym b y Y) gR pR]
  exact h i z Z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_written_pressure_covariance_without_sign
#print axioms EMClassification.Tod4.actualFilling_global_pressure_positive_from_same_finite_cover
