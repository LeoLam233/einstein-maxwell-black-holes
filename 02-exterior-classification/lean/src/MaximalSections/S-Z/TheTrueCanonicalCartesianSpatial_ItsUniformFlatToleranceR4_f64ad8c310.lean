import C30RTod6AnArbitraryActualPositiveSpatialThreeBlockAndNegativePhysicalDeterminantProduceTheFullLorentzFrameAndTheTrueNegativeInverseTimeColumnWithoutAnyNearEuclideanSourceAssumption
import C30RTod5TheCanonicalPositiveOuterModelFamilyPaysOneUniformPhysicalFluxAndInversePriceBeforeAnyLateFillingR3

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford
open scoped BigOperators Matrix.Norms.Elementwise
noncomputable section

/-- The raw positive-parameter Cartesian metric is itself Lorentzian
when its actual spatial slots are close to the physical flat spatial
factor. No spacelike graph is used to supply the ambient frame. -/
theorem c30rTod5_positive_cartesian_spatial_slots_at_their_true_flat_scale_pay_all_lorentz_legs_before_any_maximal_graph
    (G:Matrix Ix4 Ix4 ℝ)(a:ℝ)(ap:0<a)(sy:G.transpose=G)(gd:G.det<0)
    (price:∀i j:Ix3,|G i.succ j.succ-a*(1:Matrix Ix3 Ix3 ℝ) i j|≤a/18):
    (G⁻¹) 0 0<0 ∧
    ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,actualFillingPair4 G u v=graphMinkowskiPair (L u) (L v):=by
  apply c30rTod6_a_true_symmetric_four_gram_with_positive_spatial_block_and_negative_determinant_owns_its_exact_negative_inverse_time_and_complete_Lorentz_coframe G sy gd
  intro v vn
  let S:=∑i:Ix3,(v i)^2
  have sqle (i:Ix3): (v i)^2≤S:=Finset.single_le_sum (fun j _=>sq_nonneg (v j)) (Finset.mem_univ i)
  have V:∃i,v i≠0:=by by_contra! h;exact vn (funext h)
  have pos:0<S:=by obtain ⟨i,hi⟩:=V;exact (sq_pos_of_ne_zero hi).trans_le (sqle i)
  have b(i j:Ix3):|v i*v j|≤S:=by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j),sqle i,sqle j]
  let D(i j:Ix3):ℝ := (G i.succ j.succ-a*(1:Matrix Ix3 Ix3 ℝ) i j)*(v i*v j)
  have err(i j:Ix3):-(a/18*S)≤D i j:=by
    apply (neg_le_neg ?_).trans (neg_abs_le _)
    dsimp only [D]
    rw [abs_mul]
    exact mul_le_mul (price i j) (b i j) (abs_nonneg _) (by positivity)
  have summed:-(a/2*S)≤∑i:Ix3,∑j:Ix3,D i j:=by
    calc
      _=(∑_:Ix3,∑_:Ix3,-(a/18*S)):=by simp;ring
      _≤_:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>err i j))
  have split:spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) v=
      (∑i:Ix3,∑j:Ix3,a*(1:Matrix Ix3 Ix3 ℝ) i j*(v i*v j))+∑i:Ix3,∑j:Ix3,D i j:=by
    simp only [spinPhysicalQuadratic,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [D,actualFillingAdaptedSpatialMetric,Matrix.submatrix_apply]
    ring
  have base:(∑i:Ix3,∑j:Ix3,a*(1:Matrix Ix3 Ix3 ℝ) i j*(v i*v j))=a*S:=by
    rw [show S=∑i:Ix3,(v i)^2 from rfl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  rw [split,base]
  have nz:0<a*S:=mul_pos ap pos
  nlinarith only [summed,nz]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_positive_cartesian_spatial_slots_at_their_true_flat_scale_pay_all_lorentz_legs_before_any_maximal_graph
