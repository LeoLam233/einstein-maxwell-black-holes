import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_FLUX_DERIVATIVE_R4
import TOD6_HORIZON_WRITTEN_DUAL_VECTOR

open Set Filter Function Matrix
open scoped BigOperators
namespace EMClassification.Tod4
noncomputable section

def actualOuterSlopeChord (p : SpaceModel) (s : ℝ) : GraphSlopeField :=
  fun _ i=>s*p i

def actualOuterPhysicalFluxPair (G : Cov2) (x : SpaceTimeModel)
    (p a : SpaceModel) (s : ℝ) : ℝ :=
  ∑ i : Ix3,stationaryGraphSpatialFlux G (actualOuterSlopeChord p s) x i*a i

theorem actualOuter_chord_pressure_and_pair_read_same_physical_flux
    (G : Cov2) (x : SpaceTimeModel) (p : SpaceModel)
    (neg : (G x).det<0) (sym : ((G x)⁻¹).transpose=(G x)⁻¹) (s : ℝ) :
    let q := (G x)⁻¹
    let a := -q 0 0
    let c := -(∑ i : Ix3,q i.succ 0*p i)
    let n := ∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*p i*p j
    stationaryGraphPressure G (actualOuterSlopeChord p s) x=a-2*c*s-n*s^2 ∧
    actualOuterPhysicalFluxPair G x p p s=graphFluxRay (Real.sqrt (-(G x).det)) a c n s := by
  intro q a c n
  have S (i : Ix3) : q 0 i.succ=q i.succ 0 :=
    (congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i.succ 0) sym)
  have f (i : Ix3) : (∑ j : Ix3,q i.succ j.succ*(s*p j))=
      s*(∑ j : Ix3,q i.succ j.succ*p j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  have P : stationaryGraphPressure G (actualOuterSlopeChord p s) x=a-2*c*s-n*s^2 := by
    have U : (∑ i : Ix3,q 0 i.succ*(s*p i))=s*∑ i : Ix3,q i.succ 0*p i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by rw [S i]; ring)
    have V : (∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*(s*p i)*(s*p j))=s^2*n := by
      dsimp only [n]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    change 0-q 0 0+2*(∑ i : Ix3,q 0 i.succ*(s*p i))-
      (∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*(s*p i)*(s*p j))=_
    rw [U,V]
    dsimp only [a,c]
    ring
  refine ⟨P,?_⟩
  let m := Real.sqrt (-(G x).det)
  let r := Real.sqrt (a-2*c*s-n*s^2)
  have W :
      (∑ i : Ix3,(s*(∑ j : Ix3,q i.succ j.succ*p j)-q i.succ 0)*p i)=s*n+c := by
    let A := fun i : Ix3=>s*(∑ j : Ix3,q i.succ j.succ*p j)*p i
    let B := fun i : Ix3=>q i.succ 0*p i
    have E₁ : (∑ i : Ix3,(s*(∑ j : Ix3,q i.succ j.succ*p j)-q i.succ 0)*p i)=
        (∑ i : Ix3,A i)-(∑ i : Ix3,B i) := by
      simp only [sub_mul,Finset.sum_sub_distrib,A,B]
    have E₂ : (∑ i : Ix3,A i)=s*n := by
      change (∑ i : Ix3,A i)=s*(∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*p i*p j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      calc
        A i=s*((∑ j : Ix3,q i.succ j.succ*p j)*p i) := by dsimp only [A]; ring
        _=_ := by
          rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
    rw [E₁,E₂]
    exact sub_eq_add_neg _ _
  unfold actualOuterPhysicalFluxPair graphFluxRay
  simp_rw [stationaryGraphFlux_original_formula G _ x _ neg,P]
  calc
    _= (m/r)*(∑ i : Ix3,(s*(∑ j : Ix3,q i.succ j.succ*p j)-q i.succ 0)*p i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      change (m*((∑ j : Ix3,q i.succ j.succ*(s*p j))-q i.succ 0)/r)*p i=_
      rw [f]
      ring
    _=_ := by rw [W]; change (m/r)*(s*n+c)=m*(c+s*n)/r; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_chord_pressure_and_pair_read_same_physical_flux
