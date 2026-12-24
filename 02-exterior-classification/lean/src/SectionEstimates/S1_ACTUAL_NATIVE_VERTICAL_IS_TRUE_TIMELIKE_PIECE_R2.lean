import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A retained real timelike vertical segment is a genuine
future TimelikePiece from its lower physical graph height to its
upper height. It is the same affine line through the native box. -/
theorem ClassificationInput.actualS1_future_vertical_in_native_chart_is_actual_timelike_piece
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (z : SpaceTimeModel)
    (x : SpaceModel) (a b : ℝ) (lt : a<b) :
    let e := extChartAt STModel q
    let L := fun t=>z+A (t,x)
    (∀ t∈Icc a b,L t∈e.target ∧ ChartTimelike (coordTensor H.g q)
      (writtenTime H.timeDirection q) (L t) (A (1,0))) →
    TimelikePiece H.g H.timeDirection (e.symm (L a)) (e.symm (L b)) := by
  intro e L V
  let w := (b-a) • A (1,0)
  let f := fun t : ℝ=>L a+t • w
  have fRead (t : ℝ) : f t=L (a+t*(b-a)) := by
    change (z+A (a,x))+t • ((b-a) • A (1,0))=z+A (a+t*(b-a),x)
    rw [smul_smul,←A.map_smul,add_assoc,←A.map_add]
    congr 2
    apply Prod.ext
    · change a+(t*(b-a))*1=a+t*(b-a)
      ring
    · change x+(t*(b-a)) • (0:SpaceModel)=x
      rw [smul_zero,add_zero]
  have cut (u : ℝ) (U : u∈Icc (0:ℝ) 1) : a+u*(b-a)∈Icc a b := by
    have L := mul_nonneg U.1 (sub_nonneg.mpr lt.le)
    have H := mul_le_of_le_one_left (sub_nonneg.mpr lt.le) U.2
    exact ⟨by linarith only [L],by linarith only [H]⟩
  have fC : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have target : MapsTo f (Icc (0:ℝ) 1) e.target := fun u U=>by
    rw [fRead]
    exact (V _ (cut _ U)).1
  have der (t : ℝ) : HasDerivAt f w t := by
    simpa only [f,id_eq,one_smul] using ((hasDerivAt_id t).smul_const w).const_add (L a)
  have timelike (t : ℝ) (T : t∈Ioo (0:ℝ) 1) :
      ChartTimelike (coordTensor H.g q) (writtenTime H.timeDirection q) (f t) w := by
    let G := coordTensor H.g q
    let o := writtenTime H.timeDirection q
    let v := A (1,0)
    have V' : ChartTimelike G o (f t) v := (fRead t).symm ▸ (V _ (cut _ (Ioo_subset_Icc_self T))).2
    have k : 0<b-a := sub_pos.mpr lt
    change chartB G (f t) ((b-a) • v) ((b-a) • v)<0 ∧ chartB G (f t) ((b-a) • v) (o (f t))<0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact ⟨mul_neg_of_pos_of_neg k (mul_neg_of_pos_of_neg k V'.1),
      mul_neg_of_pos_of_neg k V'.2⟩
  have unit : TimelikePiece H.g H.timeDirection (e.symm (f 0)) (e.symm (f 1)) :=
    actualTimelikePiece_of_inverseChart H.g H.timeDirection q f (fun _=>w) fC.continuousOn target
      (fun t _=>der t) (fun t T=>(chartTimelike_iff H.g H.timeDirection q (f t)
        (target (Ioo_subset_Icc_self T)) w).mp (timelike t T))
  have E : a+(b-a)=b := by ring
  simpa only [fRead,zero_mul,add_zero,one_mul,E] using unit

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_future_vertical_in_native_chart_is_actual_timelike_piece
