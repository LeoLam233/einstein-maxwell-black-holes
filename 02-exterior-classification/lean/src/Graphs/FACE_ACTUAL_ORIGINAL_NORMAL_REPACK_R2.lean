import TOD2_CORNER_ORIGINAL_NORMAL_EXP_RETURN_GERM
import TOD4_GRAPH_FACE_ACTUAL_ANGULAR_HOMOGENEITY_R4
import TOD4_GRAPH_FACE_ACTUAL_BOOST_TAYLOR_PARITY_R4

/-! The Euclidean four-slot proof chart uses the original
double-null normal coordinates in slots 0 and 1. It is a fixed
linear repacking, so the same period acts by the same positive
reciprocal diagonal, without mixing Taylor jets. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceNormalRepack : SpaceTimeModel→L[ℝ]OriginalCornerNormalCoordinates :=
  let p := fun i : Ix4=>(PiLp.proj 2 (fun _ : Ix4=>ℝ) i : SpaceTimeModel→L[ℝ]ℝ)
  ((p 0).prod (p 1)).prod ((p 2).prod (p 3))

theorem actualFaceNormalRepack_read (x : SpaceTimeModel) :
    actualFaceNormalRepack x=((x 0,x 1),(x 2,x 3)) := rfl

def actualFaceWritingBoost (a : ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  ∑ i : Ix4,(PiLp.proj 2 (fun _ : Ix4=>ℝ) i).smulRight (actualFaceBoostScalar a i • actualFaceAmbientAxis i)

theorem actualFaceWritingBoost_read (a : ℝ) (x : SpaceTimeModel) (i : Ix4) :
    actualFaceWritingBoost a x i=actualFaceBoostScalar a i*x i := by
  unfold actualFaceWritingBoost
  rw [_root_.sum_apply]
  change (∑ j : Ix4,x j*(actualFaceBoostScalar a j*actualFaceAmbientAxis j i))=_
  rw [Finset.sum_eq_single i]
  · rw [actualFaceAmbientAxis_read,ite_eq_left rfl,mul_one,mul_comm]
  · intro j _ hj
    rw [actualFaceAmbientAxis_read,ite_eq_right (Ne.symm hj),mul_zero,mul_zero]
  · exact fun e=>(e (Finset.mem_univ i)).elim

theorem actualFaceWritingBoost_axes (a : ℝ) (i : Ix4) :
    actualFaceWritingBoost a (actualFaceAmbientAxis i)=actualFaceBoostScalar a i • actualFaceAmbientAxis i := by
  apply PiLp.ext
  intro j
  rw [actualFaceWritingBoost_read]
  change actualFaceBoostScalar a j*actualFaceAmbientAxis i j=actualFaceBoostScalar a i*actualFaceAmbientAxis i j
  by_cases q : j=i
  · rw [q]
  · rw [actualFaceAmbientAxis_read,ite_eq_right q,mul_zero,mul_zero]

theorem actualFaceWritingBoost_fixes_axis (a : ℝ) (x : SpaceTimeModel) (hx : actualGraphNormalRadius x=0) :
    actualFaceWritingBoost a x=x := by
  have Z : actualFaceNormalProjection x=0 := norm_eq_zero.mp ((actualFaceNormalProjection_norm x).trans hx)
  have X (i : Ix4) (hi : i=0 ∨ i=1) : x i=0 := by
    rw [←show actualFaceNormalProjection x i=x i by rw [actualFaceNormalProjection_read,ite_eq_left hi],Z]
    rfl
  apply PiLp.ext
  intro i
  rw [actualFaceWritingBoost_read]
  fin_cases i
  · change actualFaceBoostScalar a 0*x 0=x 0
    rw [X 0 (Or.inl rfl),mul_zero]
  · change actualFaceBoostScalar a 1*x 1=x 1
    rw [X 1 (Or.inr rfl),mul_zero]
  · have e : actualFaceBoostScalar a 2=1 := by norm_num [actualFaceBoostScalar,actualFaceBoostExponent]
    change actualFaceBoostScalar a 2*x 2=x 2
    rw [e,one_mul]
  · have e : actualFaceBoostScalar a 3=1 := by norm_num [actualFaceBoostScalar,actualFaceBoostExponent]
    change actualFaceBoostScalar a 3*x 3=x 3
    rw [e,one_mul]

theorem actualFaceWritingBoost_reads_original_normal_diagonal (a : ℝ) (x : SpaceTimeModel) :
    actualFaceNormalRepack (actualFaceWritingBoost a x)=originalCornerDiagonal a (actualFaceNormalRepack x) := by
  rw [original_corner_diagonal_coords,actualFaceNormalRepack_read,actualFaceNormalRepack_read]
  simp only [actualFaceWritingBoost_read,actualFaceBoostScalar,actualFaceBoostExponent]
  norm_num

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceWritingBoost_axes
#print axioms EMClassification.Tod4.actualFaceWritingBoost_reads_original_normal_diagonal
