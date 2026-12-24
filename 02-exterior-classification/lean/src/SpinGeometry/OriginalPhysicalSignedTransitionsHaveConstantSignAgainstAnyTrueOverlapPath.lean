import C30RSeatSpin.OriginalPhysicalSingularPrimitiveBuildsTheSamePointwiseSignedSpinTransitions
import C30RSeatSpin.OriginalPhysicalCorrectedVertexSignsForceOneSmoothLocalOverlapSignAlongEachTrueEdge

/-! The discontinuous vertex representatives are not smoothed. Instead
the signed transition constructed from them has constant difference
from any continuous lift along a true physical overlap path. This uses
both corrected edge books on precisely the same original singular edge. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}
variable {P : ActualOriginalPhysicalSingularSpinChoices A o}
variable {a : NativeChain M 1→ₗ[ZMod 2]ZMod 2}

theorem original_pointwise_spin_transition_has_constant_relative_sign_along_each_actual_overlap_path
    (C : ActualOriginalChartCorrectedVertexData P a) (p q : M)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (ep : C(NativeSimplex 1,(A.chart p).source))
    (eq : C(NativeSimplex 1,(A.chart q).source))
    (same : (actualOriginalMeasuringChartInclusion A p).comp ep=
      (actualOriginalMeasuringChartInclusion A q).comp eq)
    (L : C(NativeSimplex 1,NativeSpinQuaternion))
    (ln : ∀t,nativeSpinQNorm (L t)=1)
    (lm : ∀t,nativeSpinQMatrix (L t)=A.signedSpinRotation o p q (A.chart p (ep t).val)) :
    let ε (j : Fin 2) := actualNativeRelativeSpinSign (L (StdSimplex.single j))
      (ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift C p q (ep (StdSimplex.single j)).val)
    ε 0=ε 1 := by
  intro ε
  let x (t : NativeSimplex 1) : M := (ep t).val
  have qp (t : NativeSimplex 1) : (eq t).val=x t :=
    (congrArg (fun e : C(NativeSimplex 1,M)=>e t) same).symm
  have ps (t : NativeSimplex 1) : x t∈(A.chart p).source := (ep t).property
  have qs (t : NativeSimplex 1) : x t∈(A.chart q).source := qp t ▸ (eq t).property
  let Rp (t : NativeSimplex 1) := A.signedSpinRotation o p (x t) (A.chart p (x t))
  let Rq (t : NativeSimplex 1) := A.signedSpinRotation o q (x t) (A.chart q (x t))
  let R (t : NativeSimplex 1) := A.signedSpinRotation o p q (A.chart p (x t))
  let G := P.E ((actualOriginalMeasuringChartInclusion A p).comp ep)
  let E (t : NativeSimplex 1) := G.F.mat (x t) t
  let Up := C.U p
  let Uq := C.U q
  have Mp (t : NativeSimplex 1) :
      nativeSpinQMatrix (Up.E ep t)=(Rp t).transpose*E t := by
    rw [Up.emat ep t (x t) (A.memSource (x t)),C.Fread p (x t) (ep t)]
  have Mq (t : NativeSimplex 1) :
      nativeSpinQMatrix (Uq.E eq t)=(Rq t).transpose*E t := by
    have h : (actualOriginalMeasuringChartInclusion A q) (eq t)∈(A.chart (x t)).source := by
      change (eq t).val∈(A.chart (x t)).source
      rw [qp t]
      exact A.memSource _
    rw [Uq.emat eq t (x t) h,C.Fread q (x t) (eq t),←same,qp t]
  have comp (t : NativeSimplex 1) : Rq t*R t=Rp t :=
    A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos (ps t) (qs t) (A.memSource _)
  have comm (t : NativeSimplex 1) : nativeSpinQMatrix (L t)*nativeSpinQMatrix (Up.E ep t)=
      nativeSpinQMatrix (Uq.E eq t) := by
    have T := A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
      o unit sym pos (ps t) (qs t)
    have inv : R t*(R t).transpose=1 :=
      actual_physical_unit_matrix_has_both_transpose_inverse_laws _ T.1 T.2.1
    have e : R t*(Rp t).transpose=(Rq t).transpose := by
      rw [←comp t,Matrix.transpose_mul,←Matrix.mul_assoc,inv,Matrix.one_mul]
    rw [Mp t,Mq t,lm t]
    change R t*((Rp t).transpose*E t)=(Rq t).transpose*E t
    rw [←Matrix.mul_assoc,e]
  let v (j : Fin 2) : NativeSimplex 1 := StdSimplex.single j
  let vp (j : Fin 2) := Up.V (ep (v j))
  let vq (j : Fin 2) := Uq.V (eq (v j))
  let s (j : Fin 2) := G.V.q j
  have vpm (j : Fin 2) : nativeSpinQMatrix (vp j)=Rp (v j) := by
    rw [show vp j=Up.V (ep (v j)) from rfl,Up.vmat,C.Fread p]
    rfl
  have vqm (j : Fin 2) : nativeSpinQMatrix (vq j)=Rq (v j) := by
    rw [show vq j=Uq.V (eq (v j)) from rfl,Uq.vmat]
    change (C.F q).mat (eq (v j)).val (eq (v j))=_
    rw [C.Fread q,qp (v j)]
  have em (j : Fin 2) : nativeSpinQMatrix (s j)=E (v j) := G.V.matrix j
  have prod₁ (j : Fin 2) :
      nativeSpinQMatrix (vq j)*nativeSpinQMatrix (L (v j))=nativeSpinQMatrix (vp j) := by
    rw [vqm,lm,vpm]
    exact comp _
  have prod₂ (j : Fin 2) :
      nativeSpinQMatrix (vp j)*nativeSpinQMatrix (Up.E ep (v j))=nativeSpinQMatrix (s j) := by
    have T := A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
      o unit sym pos (ps (v j)) (A.memSource (x (v j)))
    have inv : Rp (v j)*(Rp (v j)).transpose=1 :=
      actual_physical_unit_matrix_has_both_transpose_inverse_laws _ T.1 T.2.1
    rw [vpm,Mp,em,←Matrix.mul_assoc,inv,Matrix.one_mul]
  let e (j : Fin 2) := actualNativeRelativeSpinSign (nativeSpinQProduct (vq j) (L (v j))) (vp j)
  let dp (j : Fin 2) := C.d p (ep (v j))
  let dq (j : Fin 2) := C.d q (eq (v j))
  have edgeCost : (Up.endpointCharge ep 0+Up.endpointCharge ep 1)+
      (Uq.endpointCharge eq 0+Uq.endpointCharge eq 1)=e 0+e 1 := by
    have l := the_two_true_original_edge_books_measure_the_change_of_their_one_actual_overlap_lift_only_at_their_endpoints
      (Up.E ep) (Uq.E eq) L (Up.enorm ep) (Uq.enorm eq) ln comm vp vq s
      (fun _=>Up.vnorm _) (fun _=>Uq.vnorm _) G.V.norm prod₁ prod₂
    rw [ActualOriginalFramedSpaceEdgeBook.endpointCharge,
      ActualOriginalFramedSpaceEdgeBook.endpointCharge,
      ActualOriginalFramedSpaceEdgeBook.endpointCharge,
      ActualOriginalFramedSpaceEdgeBook.endpointCharge,←same]
    exact l
  have left : a (nativeGenerator ((actualOriginalMeasuringChartInclusion A p).comp ep))+
      Up.endpointCharge ep 0+Up.endpointCharge ep 1=dp 1+dp 0 := C.corrected p ep
  have right : a (nativeGenerator ((actualOriginalMeasuringChartInclusion A p).comp ep))+
      Uq.endpointCharge eq 0+Uq.endpointCharge eq 1=dq 1+dq 0 := by
    rw [same]
    exact C.corrected q eq
  have good := two_original_vertex_corrections_make_the_relative_overlap_sign_identical_at_the_two_true_endpoints
    _ _ _ _ _ _ _ _ _ _ _ edgeCost left right
  have point (j : Fin 2) : ε j=dq j+dp j+e j := by
    let Qp := ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex C p (x (v j))
    let Qq := ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex C q (x (v j))
    let K := ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift C p q (x (v j))
    have Qpn := (ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex_reads C p _ (ps (v j))).1
    have Qqn := (ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex_reads C q _ (qs (v j))).1
    have Kp := ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_physical C p q _
      (ps (v j)) (qs (v j)) unit sym pos
    have qprod : nativeSpinQProduct Qq K=Qp := by
      change nativeSpinQProduct Qq (nativeSpinQProduct (nativeSpinQConj Qq) Qp)=Qp
      rw [←actual_spin_quaternion_product_assoc,actual_native_spin_product_conjugate_right Qq Qqn,
        actual_native_spin_product_unit_left]
    have compare : actualNativeRelativeSpinSign (nativeSpinQProduct Qq (L (v j))) Qp=ε j := by
      rw [←qprod]
      rw [actual_native_relative_spin_sign_of_the_same_two_quaternion_products Qqn Qqn
        (ln _) Kp.1 rfl ((lm _).trans Kp.2.symm),actual_native_relative_spin_sign_self Qq Qqn,zero_add]
    have pv : Qp=actualSpinLiftSign (dp j) (vp j) := by
      change ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex C p (x (v j))=_
      rw [ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex,dite_eq_left (ps (v j))]
    have qv : Qq=actualSpinLiftSign (dq j) (vq j) := by
      change ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex C q (x (v j))=_
      rw [ActualOriginalChartCorrectedVertexData.nativeCorrectedVertex,dite_eq_left (qs (v j))]
      have R : (⟨x (v j),qs (v j)⟩ : (A.chart q).source)=eq (v j) := Subtype.ext (qp (v j)).symm
      rw [R]
    have pr : nativeSpinQNorm (nativeSpinQProduct (vq j) (L (v j)))=1 := by
      rw [actual_spin_quaternion_norm_product,show nativeSpinQNorm (vq j)=1 from Uq.vnorm _,ln,mul_one]
    have compare' := actual_native_relative_spin_sign_after_changing_both_true_unit_lifts
      (nativeSpinQProduct (vq j) (L (v j))) (vp j) pr (Up.vnorm _)
      ((actual_spin_quaternion_real_rotation_composes _ _).trans (prod₁ j)) (dq j) (dp j)
    have h : nativeSpinQProduct (actualSpinLiftSign (dq j) (vq j)) (L (v j))=
        actualSpinLiftSign (dq j) (nativeSpinQProduct (vq j) (L (v j))) := by
      simpa only [actualSpinLiftSign,ite_true,add_zero] using
        (actual_spin_lift_sign_product (dq j) 0 (vq j) (L (v j)))
    rw [pv,qv,h] at compare
    exact compare.symm.trans compare'
  rw [point 0,point 1]
  exact good

#print axioms original_pointwise_spin_transition_has_constant_relative_sign_along_each_actual_overlap_path
end
end EMClassification.Tod3.SpinClifford
