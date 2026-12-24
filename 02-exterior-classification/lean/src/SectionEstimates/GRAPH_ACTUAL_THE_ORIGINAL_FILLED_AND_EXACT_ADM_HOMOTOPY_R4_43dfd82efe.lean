import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTER_SAME_HEIGHT
import integration_tod3.RestActualTimelikeCoefficientDomain

namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.ChartCovariance
  EMClassification.Tod3.RestHarmonic EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

def actualFillingReadOriginalADMShift (g : Matrix Ix4 Ix4 ℝ) (i : Ix3) : ℝ :=
  -g⁻¹ i.succ 0 / g⁻¹ 0 0

private theorem realFillingInverseCongruence
    (C g h : Matrix Ix4 Ix4 ℝ) (cu : IsUnit C.det) (gu : IsUnit g.det)
    (hu : IsUnit h.det) (E : g=C.transpose*h*C) :
    C*g⁻¹*C.transpose=h⁻¹ := by
  let K := (C.transpose)⁻¹
  have U : IsUnit C.transpose.det := by rw [Matrix.det_transpose]; exact cu
  have L : K*C.transpose=1 := Matrix.nonsing_inv_mul _ U
  have rope : C.transpose*(h*(C*g⁻¹))=1 := by
    calc
      _=g*g⁻¹ := by rw [E]; simp only [Matrix.mul_assoc]
      _=1 := Matrix.mul_nonsing_inv _ gu
  have c : h*(C*g⁻¹)=K := by
    calc
      _=(K*C.transpose)*(h*(C*g⁻¹)) := by rw [L,Matrix.one_mul]
      _=K := by rw [Matrix.mul_assoc,rope,Matrix.mul_one]
  have a : h*(C*g⁻¹*C.transpose)=1 := by rw [←Matrix.mul_assoc,c,L]
  calc
    _=(h⁻¹*h)*(C*g⁻¹*C.transpose) := by rw [Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
    _=h⁻¹ := by rw [Matrix.mul_assoc,a,Matrix.mul_one]

set_option maxHeartbeats 11000000 in
/-- Reading the shift from the actual original Lorentz Gram gives
a true spatial vector on stationary overlaps. In particular no
independent choice of a shift field is used in the homotopy. -/
theorem actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    (J : Matrix Ix3 Ix3 ℝ) (g h : Matrix Ix4 Ix4 ℝ)
    (gg : g.det≠0) (hh : h.det≠0)
    (E : g=(actualFillingStationaryBlock J).transpose*h*actualFillingStationaryBlock J) :
    let Q := g⁻¹
    let V := h⁻¹
    Q 0 0=V 0 0 ∧ J.mulVec (actualFillingReadOriginalADMShift g)=actualFillingReadOriginalADMShift h := by
  intro Q V
  let C := actualFillingStationaryBlock J
  have gD : g.det=C.det*h.det*C.det := by rw [E,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  have cU : IsUnit C.det := isUnit_iff_ne_zero.mpr (fun h=>gg (by rw [gD,h,zero_mul,zero_mul]))
  have inv : C*Q*C.transpose=V := realFillingInverseCongruence C g h cU
    (isUnit_iff_ne_zero.mpr gg) (isUnit_iff_ne_zero.mpr hh) E
  have time (i : Ix4) : V i 0=C.mulVec (fun j=>Q j 0) i := by
    rw [←inv]
    change (∑ j : Ix4,(C*Q) i j*C 0 j)=(C*Q) i 0
    rw [Fin.sum_univ_succ]
    simp [C,actualFillingStationaryBlock]
  have a : Q 0 0=V 0 0 := by
    rw [time]
    change Q 0 0=∑ j : Ix4,C 0 j*Q j 0
    rw [Fin.sum_univ_succ]
    simp [C,actualFillingStationaryBlock]
  have s (i : Ix3) : V i.succ 0=J.mulVec (fun j=>Q j.succ 0) i := by
    rw [time]
    exact actualFilling_stationary_block_same_spatial_raise J (fun k=>Q k 0) i
  refine ⟨a,?_⟩
  funext i
  change (∑ j : Ix3,J i j*(-Q j.succ 0/Q 0 0))= -V i.succ 0/V 0 0
  rw [←a,s]
  change (∑ j : Ix3,J i j*(-Q j.succ 0/Q 0 0))=-(∑ j : Ix3,J i j*Q j.succ 0)/Q 0 0
  rw [←Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem physicalFillingShearAdd
    (Z : Ix3→ℝ) (s t : ℝ) :
    actualFillingADMShear Z s*actualFillingADMShear Z t=actualFillingADMShear Z (s+t) := by
  let z (k : ℝ) := fun i=>k*actualFillingADMSpatialShift Z i
  let w := actualFillingADMTimeCovector
  let A (k : ℝ) := rankTerm (z k) w
  have read (k : ℝ) : actualFillingADMShear Z k=1+A k := by
    simp [actualFillingADMShear,actualRankA,A,z,w]
  have cross : A s*A t=0 := by
    ext i j
    change (∑ k : Ix4,rankTerm (z s) w i k*rankTerm (z t) w k j)=0
    simp only [rankTerm_slot]
    rw [Fin.sum_univ_succ]
    simp [z,w,actualFillingADMSpatialShift,actualFillingADMTimeCovector]
  simp only [read,add_mul,mul_add,one_mul,mul_one,cross,add_zero]
  ext i j
  simp only [Matrix.add_apply,A,rankTerm_slot,z]
  ring

theorem actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter
    (g : Matrix Ix4 Ix4 ℝ) (Z : Ix3→ℝ) (s t : ℝ) :
    actualFillingADMShiftMatrix (actualFillingADMShiftMatrix g Z s) Z t=
      actualFillingADMShiftMatrix g Z (s+t) := by
  let A := actualFillingADMShear Z s
  let B := actualFillingADMShear Z t
  let E := actualFillingADMShear Z (s+t)
  change 1 • (B.transpose*(1 • (A.transpose*g*A))*B)=1 • (E.transpose*g*E)
  simp only [one_smul]
  calc
    _=(A*B).transpose*g*(A*B) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _=_ := by rw [physicalFillingShearAdd]

private theorem physicalFillingShearZero (g : Matrix Ix4 Ix4 ℝ) (v : Ix3→ℝ) :
    actualFillingADMShiftMatrix g v 0=g := by
  have Z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
    ext i j
    simp only [rankTerm_slot,zero_mul,Matrix.zero_apply]
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,Z,
    add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

set_option maxHeartbeats 22000000 in
/-- C30R initial compact filling deformation from the original
stationary geometry. The static matrix underneath the family and
the shift are reconstructed on its actual overlapping charts.
The zero parameter has its true negative inverse clock slot and
zero mixed inverse time slots; at parameter one we recover the
identical original filled metric, not a second metric with merely
the same light cone. -/
theorem actualFilling_the_same_real_filled_temporal_stationary_metric_produces_the_true_zero_and_one_ADM_metric_endpoints
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (g : B→SpaceModel→Matrix Ix4 Ix4 ℝ)
    (gS : ∀ p i j,ContDiffOn ℝ ∞ (fun x=>g p x i j) (A.chart p).target)
    (gN : ∀ p y,y∈(A.chart p).target→(g p y).det<0)
    (gSym : ∀ p y,y∈(A.chart p).target→(g p y).transpose=g p y)
    (time : ∀ p y,y∈(A.chart p).target→(g p y)⁻¹ 0 0<0)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (cov : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      let C := actualFillingStationaryBlock (actualSpatialJacobian (A.transition p q) (A.chart p x))
      g p (A.chart p x)=C.transpose*g q (A.chart q x)*C) :
    ∃ D : ActualFillingNativeADMAtlas A,
      (∀ p y,D.shift p y=actualFillingReadOriginalADMShift (g p y))∧
      (∀ p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=g p y)∧
      (∀ s p y,y∈(A.chart p).target→((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0=
        (g p y)⁻¹ 0 0)∧
      ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
        ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0 := by
  let Z (p : B) (y : SpaceModel) := actualFillingReadOriginalADMShift (g p y)
  let h (p : B) (y : SpaceModel) := actualFillingADMShiftMatrix (g p y) (Z p y) (-1)
  have zS (p : B) (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Z p y i) (A.chart p).target := by
    have I (i j : Ix4) := actualMatrix_inverse_coefficient_contDiffOn (A.chart p).target (g p)
      (gS p) (fun y Y=>(gN p y Y).ne) i j
    exact (I i.succ 0).neg.div (I 0 0) (fun y Y=>(time p y Y).ne)
  have zC (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
      (actualSpatialJacobian (A.transition p q) (A.chart p x)).mulVec (Z p (A.chart p x))=
        Z q (A.chart q x) :=
    (actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
      _ (g p (A.chart p x)) (g q (A.chart q x)) (gN p _ ((A.chart p).map_source X.1)).ne
      (gN q _ ((A.chart q).map_source X.2)).ne (cov p q x X)).2
  let D : ActualFillingNativeADMAtlas A :=
    { metric := h
      shift := Z
      smoothMetric := fun p i j=>actualFilling_ADM_shear_reads_smooth_stationary_field
        ⟨(A.chart p).target,(A.chart p).open_target⟩ (g p) (Z p) (gS p) (zS p) (-1) i j
      smoothShift := zS
      negative := fun p y Y=>by
        change (actualFillingADMShiftMatrix (g p y) (Z p y) (-1)).det<0
        rw [(actualFilling_shift_same_true_density_and_inverse_time_slot _ _ _ (isUnit_iff_ne_zero.mpr (gN p y Y).ne)).1]
        exact gN p y Y
      symmetric := fun p y Y=>by
        change (actualFillingADMShiftMatrix (g p y) (Z p y) (-1)).transpose=
          actualFillingADMShiftMatrix (g p y) (Z p y) (-1)
        unfold actualFillingADMShiftMatrix actualRankMetric
        simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,gSym p y Y,Matrix.mul_assoc]
      transitionC2 := tr
      metricChange := fun p q x X=>actualFilling_ADM_family_same_stationary_metric_across_spatial_charts
        _ _ _ _ _ (-1) (cov p q x X) (zC p q x X)
      shiftChange := zC }
  have all (s : ℝ) (p : B) (y : SpaceModel) :
      D.metricAt s p (actualFillingNativeADMRead p y)=actualFillingADMShiftMatrix (g p y) (Z p y) (-1+s) := by
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    exact actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter (g p y) (Z p y) (-1) s
  refine ⟨D,fun _ _=>rfl,?_,?_,?_⟩
  · intro p y
    rw [all,neg_add_cancel,physicalFillingShearZero]
  · intro s p y Y
    rw [all,(actualFilling_shift_same_true_density_and_inverse_time_slot _ _ _
      (isUnit_iff_ne_zero.mpr (gN p y Y).ne)).2]
    simp only [actualFillingADMSpatialShift,Fin.cases_zero,mul_zero,zero_mul,add_zero,sub_zero]
  · intro p y Y i
    rw [all,(actualFilling_shift_same_true_density_and_inverse_time_slot _ _ _
      (isUnit_iff_ne_zero.mpr (gN p y Y).ne)).2]
    simp only [add_zero,actualFillingADMSpatialShift,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_mul,
      add_zero,sub_zero]
    change (g p y)⁻¹ i.succ 0-(-1)*((-((g p y)⁻¹ i.succ 0)/(g p y)⁻¹ 0 0)*((g p y)⁻¹ 0 0))=0
    field_simp [(time p y Y).ne]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
#print axioms EMClassification.Tod4.actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter
#print axioms EMClassification.Tod4.actualFilling_the_same_real_filled_temporal_stationary_metric_produces_the_true_zero_and_one_ADM_metric_endpoints
