import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_SHIFT_TRUE_POLYNOMIAL
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5

/-! The filling's ADM deformation is an actual stationary
metric in each base chart, and the exact time-spatial
Jacobian commutes with the prescribed shift deformation. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFillingADMShear (Z : Ix3→ℝ) (s : ℝ) : Matrix Ix4 Ix4 ℝ :=
  actualRankA (fun i=>s*actualFillingADMSpatialShift Z i) actualFillingADMTimeCovector 1

theorem actualFilling_ADM_shear_same_time_column
    (J : Matrix Ix3 Ix3 ℝ) (Z : Ix3→ℝ) (s : ℝ) :
    actualFillingStationaryBlock J*actualFillingADMShear Z s=
      actualFillingADMShear (J.mulVec Z) s*actualFillingStationaryBlock J := by
  let C := actualFillingStationaryBlock J
  let T := fun v : Ix3→ℝ => fun i=>s*actualFillingADMSpatialShift v i
  let a := actualFillingADMTimeCovector
  have left (i : Ix4) : (∑ k : Ix4,C i k*T Z k)=T (J.mulVec Z) i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [Fin.sum_univ_succ]
      simp [C,T,actualFillingStationaryBlock,actualFillingADMSpatialShift]
    · rw [Fin.sum_univ_succ]
      change C j.succ 0*T Z 0+(∑ k : Ix3,J j k*(s*Z k)) = s*(∑ k : Ix3,J j k*Z k)
      rw [show C j.succ 0=0 from rfl,zero_mul,zero_add,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by ring)
  have right (j : Ix4) : (∑ k : Ix4,a k*C k j)=a j := by
    refine Fin.cases ?_ (fun k=>?_) j <;> rw [Fin.sum_univ_succ] <;>
      simp [C,a,actualFillingStationaryBlock,actualFillingADMTimeCovector]
  have d (Q : Ix3→ℝ) : actualFillingADMShear Q s=1+rankTerm (T Q) a := by
    simp [actualFillingADMShear,actualRankA,a,T]
  rw [d,d,mul_add,add_mul,mul_one,one_mul]
  congr 1
  ext i j
  change (∑ k : Ix4,C i k*rankTerm (T Z) a k j)=
    ∑ k : Ix4,rankTerm (T (J.mulVec Z)) a i k*C k j
  simp only [rankTerm_slot]
  calc
    _ = (∑ k : Ix4,C i k*T Z k)*a j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _=>by ring)
    _ = T (J.mulVec Z) i*a j := by rw [left]
    _ = _ := by
      rw [←right j,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by ring)

theorem actualFilling_ADM_family_same_stationary_metric_across_spatial_charts
    (J : Matrix Ix3 Ix3 ℝ) (g h : Matrix Ix4 Ix4 ℝ) (Z V : Ix3→ℝ) (s : ℝ)
    (gR : g=(actualFillingStationaryBlock J).transpose*h*actualFillingStationaryBlock J)
    (vR : J.mulVec Z=V) :
    actualFillingADMShiftMatrix g Z s=(actualFillingStationaryBlock J).transpose*
      actualFillingADMShiftMatrix h V s*actualFillingStationaryBlock J := by
  let C := actualFillingStationaryBlock J
  let L := actualFillingADMShear Z s
  let R := actualFillingADMShear V s
  have E : C*L=R*C := by
    have L := actualFilling_ADM_shear_same_time_column J Z s
    rwa [vR] at L
  change 1 • (L.transpose*g*L)=C.transpose*(1 • (R.transpose*h*R))*C
  change g=C.transpose*h*C at gR
  rw [one_smul,one_smul,gR]
  calc
    _=(C*L).transpose*h*(C*L) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _=(R*C).transpose*h*(R*C) := by rw [E]
    _=_ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]

theorem actualFilling_ADM_shear_reads_smooth_stationary_field
    (O : Opens SpaceModel) (g : SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : SpaceModel→Ix3→ℝ)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (zC : ∀ i,ContDiffOn ℝ ∞ (fun x=>Z x i) O) (s : ℝ) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>actualFillingADMShiftMatrix (g x) (Z x) s i j) O := by
  let a := actualFillingADMTimeCovector
  let T := fun x i=>s*actualFillingADMSpatialShift (Z x) i
  let D := fun x=>actualFillingADMShear (Z x) s
  have t (i : Ix4) : ContDiffOn ℝ ∞ (fun x=>T x i) O := by
    refine Fin.cases ?_ (fun j=>?_) i
    · change ContDiffOn ℝ ∞ (fun _ : SpaceModel=>s*0) O
      exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun x=>s*Z x j) O
      exact (contDiffOn_const (c:=s)).mul (zC j)
  have dr (i j : Ix4) : (fun x=>D x i j)=(fun x=>(1:Matrix Ix4 Ix4 ℝ) i j+T x i*a j) := by
    funext x
    simp [D,actualFillingADMShear,actualRankA,a,T,rankTerm_slot]
  have d (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>D x i j) O := by
    rw [dr]
    exact contDiffOn_const.add ((t i).mul contDiffOn_const)
  have sumC (f : Ix4→SpaceModel→ℝ) (F : ∀ k,ContDiffOn ℝ ∞ (f k) O) :
      ContDiffOn ℝ ∞ (fun x=>∑ k : Ix4,f k x) O := by
    simpa only [Fin.sum_univ_four] using (((F 0).add (F 1)).add (F 2)).add (F 3)
  let M := fun x=>((D x).transpose*g x)
  have m (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>M x i j) O := by
    change ContDiffOn ℝ ∞ (fun x=>∑ k : Ix4,D x k i*g x k j) O
    exact sumC _ (fun k=>(d k i).mul (gC k j))
  have eq : (fun x=>actualFillingADMShiftMatrix (g x) (Z x) s i j)=
      fun x=>∑ k : Ix4,M x i k*D x k j := by
    funext x
    change ((1:ℝ) • (M x*D x)) i j=_
    rw [one_smul]
    rfl
  rw [eq]
  exact sumC _ (fun k=>(m i k).mul (d k j))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_ADM_family_same_stationary_metric_across_spatial_charts
#print axioms EMClassification.Tod4.actualFilling_ADM_shear_reads_smooth_stationary_field
