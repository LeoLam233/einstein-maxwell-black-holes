import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import NULL_AREA_DIVERGENCE_PRODUCT_RULE_R6
import C30RSeatEndsTheOriginalStationaryIsometryReadsBothPhysicalTensorsOnAnyActualLocallyTranslatedMaterialWriterAndEveryTrueJetOfAPeriodicCoefficientOnItsOpenAnnulusR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
local notation "E" => SpaceTimeModel

def originalDiagonalSharp (G:Cov2)(x:E)(i:Ix4):ℝ:=(G x)⁻¹ i 0-(G x)⁻¹ i 1
def originalDiagonalInverseSquare (G:Cov2)(x:E):ℝ:=originalDiagonalSharp G x 0-originalDiagonalSharp G x 1
def originalDiagonalUnitNormal (G:Cov2)(x:E):E:=
 WithLp.toLp 2 (fun i:Ix4=>originalDiagonalSharp G x i /(Real.sqrt (-(originalDiagonalInverseSquare G x))))
def originalDiagonalMeanCurvature (G:Cov2)(x:E):ℝ:=
 chartVectorDivergence G (originalDiagonalUnitNormal G) x

/-- The real normalized gradient of A−B contracts with the original metric
to the same level covector divided by the timelike length.  Thus the
divergence below is the mean curvature of the actual diagonal slice. -/
theorem the_true_raised_diagonal_normal_reads_its_original_time_covector_and_has_square_minus_one
 (G:Cov2)(x:E)(det:(G x).det≠0)(neg:originalDiagonalInverseSquare G x<0):
 (∀i:Ix4,∑ j:Ix4,G x i j*originalDiagonalUnitNormal G x j=
  ((if i=0 then 1 else 0)-(if i=1 then 1 else 0))/Real.sqrt (-originalDiagonalInverseSquare G x)) ∧
 ∑ i:Ix4, (originalDiagonalUnitNormal G x i)*(∑j:Ix4,G x i j*originalDiagonalUnitNormal G x j)= -1:=by
 let L:=Real.sqrt (-originalDiagonalInverseSquare G x)
 have p:0<L:=Real.sqrt_pos.mpr (neg_pos.mpr neg)
 have mul(i k:Ix4):∑j:Ix4,G x i j*(G x)⁻¹ j k=(1:Matrix Ix4 Ix4 ℝ) i k:=
  congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i k) (Matrix.mul_nonsing_inv (G x) (isUnit_iff_ne_zero.mpr det))
 have row(i:Ix4):∑j:Ix4,G x i j*(originalDiagonalSharp G x j/L)=((if i=0 then 1 else 0)-(if i=1 then 1 else 0))/L:=by
   simp only [originalDiagonalSharp,mul_div_assoc',mul_sub,←Finset.sum_div,Finset.sum_sub_distrib,mul,Matrix.one_apply]
 constructor
 · exact row
 · change ∑i:Ix4,(originalDiagonalSharp G x i/L)*(∑j:Ix4,G x i j*(originalDiagonalSharp G x j/L))= -1
   simp_rw [row]
   simp only [Fin.sum_univ_four]
   norm_num
   have sq:L^2= -originalDiagonalInverseSquare G x:=Real.sq_sqrt (neg_pos.mpr neg).le
   dsimp only [originalDiagonalInverseSquare] at sq
   field_simp [p.ne']
   nlinarith only [sq]

/-- A smooth genuine double-normal extension makes its actual diagonal
mean curvature continuous at the corner. It gives a common real bound
on an open room, so positive quadrant points never use derivatives at a
fictitious ambient spacetime point. -/
theorem the_genuine_nonnull_diagonal_level_of_a_smooth_two_axis_metric_has_one_bounded_mean_curvature_in_its_whole_original_room
 (G:Cov2)(U:Set E)(uo:IsOpen U)(x:E)(xu:x∈U)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)(nd:∀z∈U,(G z).det≠0)
 (neg:originalDiagonalInverseSquare G x<0):
 ∃O:Set E,IsOpen O ∧ x∈O ∧ O⊆U ∧ ∃K>0,∀z∈O,originalDiagonalInverseSquare G z<0 ∧
 (∀i:Ix4,∑j:Ix4,G z i j*originalDiagonalUnitNormal G z j=
    ((if i=0 then 1 else 0)-(if i=1 then 1 else 0))/Real.sqrt (-originalDiagonalInverseSquare G z)) ∧
 (∑ i:Ix4,(originalDiagonalUnitNormal G z i)*(∑j:Ix4,G z i j*originalDiagonalUnitNormal G z j)= -1) ∧
 |originalDiagonalMeanCurvature G z|<K:=by
 have el(i j:Ix4):ContDiffAt ℝ ∞ (fun z=>G z i j) x:=(sm i j).contDiffAt (uo.mem_nhds xu)
 have inv(i j:Ix4):ContDiffAt ℝ ∞ (fun z=>(G z)⁻¹ i j) x:=
   (actualMatrix_inverse_coefficient_contDiffOn U G sm nd i j).contDiffAt (uo.mem_nhds xu)
 have sh(i:Ix4):ContDiffAt ℝ ∞ (fun z=>originalDiagonalSharp G z i) x:=(inv i 0).sub (inv i 1)
 have sq:ContDiffAt ℝ ∞ (originalDiagonalInverseSquare G) x:=(sh 0).sub (sh 1)
 have nc(i:Ix4):ContDiffAt ℝ ∞ (fun z=>originalDiagonalUnitNormal G z i) x:=
   (sh i).div (sq.neg.sqrt (neg_pos.mpr neg).ne') (Real.sqrt_pos.mpr (neg_pos.mpr neg)).ne'
 have d(f:E→ℝ)(hf:ContDiffAt ℝ ∞ f x)(i:Ix4):ContinuousAt (fun z=>chartPartial f z i) x:=
   ((hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=eAxis i))).continuousAt
 have S₄ (f:Ix4→E→ℝ)(fs:∀k,ContinuousAt (f k) x):ContinuousAt (fun z=>∑k:Ix4,f k z) x:=by
   simp only [Fin.sum_univ_four]
   exact (((fs 0).add (fs 1)).add (fs 2)).add (fs 3)
 have ch(a i j:Ix4):ContinuousAt (fun z=>christoffel G z a i j) x:=by
   unfold christoffel
   apply ContinuousAt.div_const
   exact S₄ _ (fun b=>(inv a b).continuousAt.mul (((d _ (el b j) i).add (d _ (el b i) j)).sub (d _ (el i j) b)))
 have mc:ContinuousAt (originalDiagonalMeanCurvature G) x:=by
   unfold originalDiagonalMeanCurvature chartVectorDivergence
   exact S₄ _ (fun i=>(d _ (nc i) i).add (S₄ _ (fun j=>(ch i i j).mul (nc j).continuousAt)))
 let K:=|originalDiagonalMeanCurvature G x|+1
 have kp:0<K:=by dsimp only [K];positivity
 have small:∀ᶠz in 𝓝 x,z∈U ∧ originalDiagonalInverseSquare G z<0 ∧ |originalDiagonalMeanCurvature G z|<K:=by
   filter_upwards [uo.mem_nhds xu,sq.continuousAt.eventually_lt continuousAt_const neg,mc.abs.eventually_lt continuousAt_const (lt_add_one _)] with z uz ng b
   exact ⟨uz,ng,b⟩
 obtain ⟨O,os,oo,ox⟩:=mem_nhds_iff.mp small
 refine ⟨O,oo,ox,fun z hz=>(os hz).1,K,kp,?_⟩
 intro z hz
 obtain ⟨uz,ng,bd⟩:=os hz
 obtain ⟨one,two⟩:=the_true_raised_diagonal_normal_reads_its_original_time_covector_and_has_square_minus_one G z (nd z uz) ng
 exact ⟨ng,one,two,bd⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_nonnull_diagonal_level_of_a_smooth_two_axis_metric_has_one_bounded_mean_curvature_in_its_whole_original_room
