import TOD4_HORIZONTAL_ACTUAL_GAUSS_CONTRACTED_R6
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4

/-! C30R scalar Gauss derivative trace in h-normal coordinates.
The split is differentiated as a germ of the same ambient
coefficients, so the curvature contributes R_h and the two
contorsion traces give exactly 2 div_h(X×c). -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

def actualHorizontalSpatialGammaSlots (h : SpatialCov2)
    (i j k : Ix3) (y : SpaceModel) : ℝ :=
  normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k

def actualHorizontalIntrinsicScalar (h : SpatialCov2) (y : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,endMatrixPair (h y) (endUnitAxis i)
    (normCutIntrinsicR (normCutIntrinsicGamma h) y (endUnitAxis i) (endUnitAxis j) (endUnitAxis j))

theorem actualHorizontal_intrinsic_scalar_at_normal_coordinates
    (h : SpatialCov2) (y : SpaceModel) (hh : h y=1)
    (hN : ∀ u v,normCutIntrinsicGamma h y u v=0)
    (hD : ∀ i j,DifferentiableAt ℝ (fun z=>normCutIntrinsicGamma h z (endUnitAxis i) (endUnitAxis j)) y) :
    actualHorizontalIntrinsicScalar h y=
      ∑ i : Ix3,∑ j : Ix3,(normCutSpatialPartial (actualHorizontalSpatialGammaSlots h j j i) y i-
        normCutSpatialPartial (actualHorizontalSpatialGammaSlots h i j i) y j) := by
  unfold actualHorizontalIntrinsicScalar
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hh,norm_endPair_axis_left,Matrix.one_mulVec,normCutIntrinsicR,hN,hN,add_zero,sub_zero]
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have D (a b c : Ix3) :
      normCutSpatialPartial (actualHorizontalSpatialGammaSlots h a b i) y c=
        fderiv ℝ (fun z=>normCutIntrinsicGamma h z (endUnitAxis a) (endUnitAxis b)) y (endUnitAxis c) i := by
    have z := (P.hasFDerivAt.comp y (hD a b).hasFDerivAt).fderiv
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis c)) z
  rw [D,D]
  rfl

theorem actualHorizontal_contorsion_derivative_trace
    (X c : SpaceModel→V3) (y : SpaceModel)
    (hC : ∀ i j k,DifferentiableAt ℝ (fun z=>horizontalContorsionSlot (X z) (c z) i j k) y) :
    (∑ i : Ix3,∑ j : Ix3,
      (normCutSpatialPartial (fun z=>horizontalContorsionSlot (X z) (c z) j j i) y i-
        normCutSpatialPartial (fun z=>horizontalContorsionSlot (X z) (c z) i j i) y j))=
      2*∑ i : Ix3,normCutSpatialPartial (fun z=>cross3 (X z) (c z) i) y i := by
  let D := fun f i=>normCutSpatialPartial f y i
  let C := fun i j k z=>horizontalContorsionSlot (X z) (c z) i j k
  let Z := fun i z=>cross3 (X z) (c z) i
  have H (i : Ix3) : (fun z=>∑ j : Ix3,C j j i z)=Z i :=
    funext (fun z=>(actualHorizontalContorsion_traces (X z) (c z) i).1)
  have H' (i : Ix3) : (fun z=>∑ j : Ix3,C j i j z)=fun z=>-Z i z :=
    funext (fun z=>(actualHorizontalContorsion_traces (X z) (c z) i).2)
  have hD (A : Ix3→SpaceModel→ℝ) (i : Ix3) (h : ∀ j,DifferentiableAt ℝ (A j) y) :
      (∑ j : Ix3,D (A j) i)=D (fun z=>∑ j : Ix3,A j z) i := by
    unfold D normCutSpatialPartial
    rw [fderiv_fun_sum (fun j _=>h j),_root_.sum_apply]
  change (∑ i : Ix3,∑ j : Ix3,(D (C j j i) i-D (C i j i) j))=2*∑ i : Ix3,D (Z i) i
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j : Ix3=>D (C i j i) j)]
  have E (i : Ix3) : (∑ j : Ix3,D (C j j i) i)=D (Z i) i := by
    rw [hD _ _ (fun j=>hC j j i),H]
  have F (i : Ix3) : (∑ j : Ix3,D (C j i j) i)= -D (Z i) i := by
    rw [hD _ _ (fun j=>hC j i j),H']
    change fderiv ℝ (fun z=>-Z i z) y (endUnitAxis i)=_
    rw [fderiv_fun_neg]
    rfl
  simp_rw [E,F,Finset.sum_neg_distrib]
  ring

theorem actualHorizontal_Gauss_derivative_trace_same_chart
    (h : SpatialCov2) (X c : SpaceModel→V3) (σ : SpaceTimeModel→L[ℝ]SpaceModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (e : Ix3→SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel)
    (normal : h (σ x)=1)
    (hN : ∀ u v,normCutIntrinsicGamma h (σ x) u v=0)
    (hV : ∀ i,σ (e i x)=endUnitAxis i)
    (hG : ∀ i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) (σ x))
    (hC : ∀ i j k,DifferentiableAt ℝ (fun z=>horizontalContorsionSlot (X z) (c z) i j k) (σ x))
    (hP : ∀ i j k,P i j k=ᶠ[𝓝 x] fun z=>actualHorizontalSpatialGammaSlots h i j k (σ z)+
      horizontalContorsionSlot (X (σ z)) (c (σ z)) i j k) :
    actualHorizontalConnectionTraceDer P e x=
      actualHorizontalIntrinsicScalar h (σ x)+2*actualHorizontalIntrinsicDivergence h
        (fun y=>cross3 (X y) (c y)) (σ x) := by
  let C := fun i j k z=>horizontalContorsionSlot (X z) (c z) i j k
  let Q := actualHorizontalSpatialGammaSlots h
  let y := σ x
  have dQ (i j k : Ix3) : DifferentiableAt ℝ (Q i j k) y := by
    let π : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
    exact π.differentiableAt.comp y (hG i j)
  have E (i j k a : Ix3) : fderiv ℝ (P i j k) x (e a x)=
      normCutSpatialPartial (Q i j k) y a+normCutSpatialPartial (C i j k) y a := by
    rw [(hP i j k).fderiv_eq]
    have L := ((dQ i j k).hasFDerivAt.add (hC i j k).hasFDerivAt).comp x σ.hasFDerivAt
    change HasFDerivAt (fun z=>Q i j k (σ z)+C i j k (σ z))
      ((fderiv ℝ (Q i j k) y+fderiv ℝ (C i j k) y).comp σ) x at L
    rw [L.fderiv,ContinuousLinearMap.comp_apply,_root_.add_apply,hV]
    rfl
  have hVZ : actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) y=
      ∑ i : Ix3,normCutSpatialPartial (fun z=>cross3 (X z) (c z) i) y i := by
    have Z (i j : Ix3) : normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) i=0 := by
      rw [show normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)=0 from hN _ _]
      rfl
    simp only [actualHorizontalIntrinsicDivergence,Z,zero_mul,Finset.sum_const_zero,add_zero]
  rw [show actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) (σ x)=_ from hVZ]
  simp only [actualHorizontalConnectionTraceDer,E]
  rw [actualHorizontal_intrinsic_scalar_at_normal_coordinates h (σ x) normal hN hG,
    ←actualHorizontal_contorsion_derivative_trace X c y hC]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Q,C]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_intrinsic_scalar_at_normal_coordinates
#print axioms EMClassification.Tod4.actualHorizontal_contorsion_derivative_trace
#print axioms EMClassification.Tod4.actualHorizontal_Gauss_derivative_trace_same_chart