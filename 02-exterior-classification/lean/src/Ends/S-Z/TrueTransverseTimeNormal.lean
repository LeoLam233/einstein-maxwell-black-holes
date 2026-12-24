import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_AFFINE_CLOCK_CUT_OF_THE_ORIGINAL_SMOOTH_HORIZON_OWNS_ITS_UNIQUE_OUTWARD_NULL_NORMAL_WITH_THE_UNIT_NEW_TIME_PAIRING_R2
import NULL_AREA_ANY_LABEL_GRAM_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- The clock and the whole native positive two-screen specify a unique
transverse physical null vector without a frame assumption at all.
Its statement annihilates every angular tangent, not just the axes
used to produce it. Hence two actual section charts pick the same vector. -/
theorem the_true_spacetime_time_column_and_its_entire_positive_two_screen_specify_exactly_one_outward_null_on_the_actual_source_and_its_two_sided_choice_of_labels
    (H:ClassificationInput (M:=M) (S:=S))(p:M)
    (D:(ℝ×(ℝ×ℝ))→L[ℝ] SpaceTimeModel)(γ:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (metric:∀a b,H.g p (D a) (D b)=γ a.2 b.2)
    (positive:∀v,v≠0→0<γ v v)(future:H.g p (D (1,0)) (H.timeDirection p)<0):
    ∃N:TVec p,H.g p (D (1,0)) N=1 ∧ (∀v:ℝ×ℝ,H.g p (D (0,v)) N=0) ∧
      H.g p N N=0 ∧ 0<H.g p N (H.timeDirection p) ∧
      ∀n:TVec p,H.g p (D (1,0)) n=1→(∀v:ℝ×ℝ,H.g p (D (0,v)) n=0)→H.g p n n=0→n=N:=by
  let e:ℝ×ℝ:=(1,0);let f:ℝ×ℝ:=(0,1)
  let k:=D (1,0);let X:=D (0,e);let Y:=D (0,f)
  have sym(v w:ℝ×ℝ):γ v w=γ w v:=(metric (0,v) (0,w)).symm.trans
    ((actualMetric_symmetry H.g H.lorentz p _ _).trans (metric (0,w) (0,v)))
  have ei:e≠0:=by intro h;have j:=congrArg Prod.fst h;change (1:ℝ)=0 at j;exact one_ne_zero j
  have fi(c:ℝ):f-c • e≠0:=by intro h;have j:=congrArg Prod.snd h;change (1:ℝ)-c*0=0 at j;linarith
  have d:=rayGramDet_positive_of_residual γ sym positive ei fi
  have gram:0<horizonScreenGramDet (H.g p) X Y:=by
    change 0<H.g p (D (0,e)) (D (0,e))*H.g p (D (0,f)) (D (0,f))-(H.g p (D (0,e)) (D (0,f)))^2
    rw [metric,metric,metric];simpa only [rayGramDet,pow_two] using d
  have z(v:ℝ×(ℝ×ℝ)):H.g p k (D v)=0:=by
    rw [show k=D (1,0) from rfl,metric];simp
  let N:=H.originalHorizonPhysicalTransverse p k X Y (H.timeDirection p)
  have slots:=H.original_horizon_physical_transverse_slots p k X Y (H.timeDirection p)
    (z (1,0)) (z (0,e)) (z (0,f)) future.ne gram.ne' future
  have uniq:=other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely
    (H.g p) k X Y (H.timeDirection p) (actualMetric_symmetry H.g H.lorentz p)
    (z (1,0)) (z (0,e)) (z (0,f)) future.ne gram.ne'
  refine ⟨N,slots.1,?_,slots.2.2.2.1,slots.2.2.2.2,?_⟩
  · intro v
    have split:((0:ℝ),v)=v.1 • ((0:ℝ),e)+v.2 • ((0:ℝ),f):=by
      rcases v with ⟨a,b⟩;simp [e,f,Prod.smul_mk,Prod.mk_add_mk]
    let g:ChartBilinear:=H.g p;let n:SpaceTimeModel:=N
    have a:g (D (0,e)) n=0:=slots.2.1
    have b:g (D (0,f)) n=0:=slots.2.2.1
    change g (D (0,v)) n=0
    rw [split];simp only [map_add,add_apply,map_smul,smul_apply,a,b,smul_zero,add_zero]
  · intro n kn an nn; exact uniq.2 n kn (an e) (an f) nn
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_spacetime_time_column_and_its_entire_positive_two_screen_specify_exactly_one_outward_null_on_the_actual_source_and_its_two_sided_choice_of_labels