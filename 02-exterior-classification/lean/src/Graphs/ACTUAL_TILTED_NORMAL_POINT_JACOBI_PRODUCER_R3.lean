import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER

/-! The real normal-chart Jacobi calculation uses the same
native normal, induced h, and metric-lowered K as the tilted
limit. The normal-coordinate frame and Weingarten coefficients
are produced from these fields, not added independently. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_normalized_immersion_makes_Lorentz_frame
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (U : chartB G (j x) (n x) (n x)= -1)
    (O : ∀ v,chartB G (j x) (n x) (fderiv ℝ j x v)=0)
    (S : ∀ v w,chartB G (j x) v w=chartB G (j x) w v)
    (I : actualGraphImmersionNativeH G j x=1) :
    let e : Ix4→SpaceTimeModel := Fin.cases (n x) (fun i=>fderiv ℝ j x (endUnitAxis i))
    ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b := by
  intro e a b
  refine Fin.cases ?_ (fun i=>?_) a <;> refine Fin.cases ?_ (fun k=>?_) b
  · exact U
  · change chartB G (j x) (n x) (fderiv ℝ j x (endUnitAxis k))=normDFrame 0 k.succ
    rw [O]
    simp [normDFrame, Ne.symm (Fin.succ_ne_zero k)]
  · change chartB G (j x) (fderiv ℝ j x (endUnitAxis i)) (n x)=normDFrame i.succ 0
    rw [S,O]
    simp [normDFrame,Fin.succ_ne_zero]
  · change actualGraphImmersionNativeH G j x i k=normDFrame i.succ k.succ
    rw [I]
    by_cases h : i=k
    · subst k
      simp [normDFrame,normFrameSign]
    · have d : i.succ≠k.succ := fun e=>h (Fin.succ_injective _ e)
      simp [normDFrame,h,d]

theorem actualGraph_same_normalized_induced_connection_vanishes
    (h : SpatialCov2) (x : SpaceModel)
    (D : ∀ i k a,fderiv ℝ (fun y=>h y i k) x a=0) (a b : SpaceModel) :
    normCutIntrinsicGamma h x a b=0 := by
  have Z (d : SpaceModel) : endMatrixDiff h x d=0 := by
    ext i k
    exact D i k d
  have K (i : Ix3) : normCutKoszulCov h x a b i=0 := by
    unfold normCutKoszulCov
    simp [Z,endMatrixPair]
  unfold normCutIntrinsicGamma
  rw [show normCutKoszulCov h x a b=0 from funext K,Matrix.mulVec_zero]
  rfl

theorem actualGraph_same_Weingarten_sum_axes
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel) (i : Ix3)
    (W : normCutPullNabla G j n x (endUnitAxis i)=
      fderiv ℝ j x (normCutShapeOperator (actualGraphImmersionNativeH G j)
        (actualGraphImmersionNativeK G j n) x (endUnitAxis i))) :
    normCutPullNabla G j n x (endUnitAxis i)=
      ∑ l : Ix3,(∑ k : Ix3,((actualGraphImmersionNativeH G j x)⁻¹) l k*
        actualGraphImmersionNativeKField G j n x (endUnitAxis i) (endUnitAxis k)) •
        fderiv ℝ j x (endUnitAxis l) := by
  let h := actualGraphImmersionNativeH G j
  let K := actualGraphImmersionNativeK G j n
  let v := normCutShapeOperator h K x (endUnitAxis i)
  rw [W]
  change fderiv ℝ j x v=_
  have E : fderiv ℝ j x v=∑ l : Ix3,v l • fderiv ℝ j x (endUnitAxis l) := by
    have Q := congrArg (fderiv ℝ j x) (sum_smul_endUnitAxis v).symm
    simpa only [map_sum,map_smul] using Q
  rw [E]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  change (∑ k : Ix3,((h x)⁻¹) l k*endMatrixPair (K x) (endUnitAxis i) (endUnitAxis k))=
    (∑ k : Ix3,((h x)⁻¹) l k*actualGraphImmersionNativeKField G j n x
      (endUnitAxis i) (endUnitAxis k))
  refine Finset.sum_congr rfl (fun k _=>?_ )
  congr 1
  exact endMatrixPair_read _ _ _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_normalized_immersion_makes_Lorentz_frame
#print axioms EMClassification.Tod4.actualGraph_same_normalized_induced_connection_vanishes
#print axioms EMClassification.Tod4.actualGraph_same_Weingarten_sum_axes