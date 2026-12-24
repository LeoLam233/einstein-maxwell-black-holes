import C30RSeatEndsTheTransverseOriginalFiniteCutRecutInTheActualAffineNormalExponentialUsesItsOwnInvariantProductABAsSmoothInwardCoordinateAndPreservesEveryOriginalAngularLabelR3
import C30RSeatEndsTheAlreadySelectedNormalExponentialOfTheRegisteredMissingArmFixesEachWholeSignedAffineCoordinateAxisAndHasAnActualSmoothTwoSidedInverseNearItsOriginalAngularMarkR2
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge GeodesicPath
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
def actualPeriodLiftedFiniteProductEvent (J:ℝ→ℝ×C→M)(κ s:ℝ)(y:C)(e:E→E)(w:(ℝ×Ω)×ℝ):M:=
  let z:=e (materialFiniteNormalPoint w.2 (w.1.1/w.2) w.1.2)
  J (κ*(z 0)*(z 1)/2) (Real.log (z 0)/κ+s,(chartAt Ω y).symm (z 2,z 3))
/-- Use the fixed material reader, not an isomorphic Fermi chart.  The
integer counts returns of the original material generator.  The physical
old section point is not required to be its absent corner origin. -/
theorem the_fixed_completed_gaussian_reader_at_an_arbitrary_actual_finite_axis_mark_pays_its_positive_smooth_product_radius_height_at_every_requested_smallness_and_realizes_the_exact_old_finite_event
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ T t:ℝ)(y:C)
    (D:ActualNativeGaussianFermiWriter H J κ T y)(kp:0<κ)(tp:0<T)
    (price:ActualRegularLogGaussianPrice H V J κ t y)(j0:∀w,J 0 w=V w)
    (vs:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) STModel ∞ V)(ρ:M→ℝ)
    (rs:ContMDiffAt STModel RModel ∞ ρ (V (t,y)))(zero:ρ (V (t,y))=0)
    (read:∀ᶠ p:M in 𝓝 (V (t,y)),∀q:H.outside,q.val=p→(q∈G↔ρ p=0))
    (trans:mfderiv STModel RModel ρ (V (t,y)) (mfderiv (RModel.prod 𝓘(ℝ,Ω)) STModel V (t,y) (1,0))≠0):
    let u:=(chartAt Ω y) y;let x:ℝ×Ω:=(0,u)
    ∀δ>0,∃n:ℕ,let a:=Real.exp (κ*(t-(n:ℝ)*T));let v:=materialFiniteNormalPoint a 0 u
      0<a ∧ a<δ ∧ D.e v=v ∧ v∈D.U ∧ ContDiffAt ℝ ∞ D.e v ∧ ContDiffAt ℝ ∞ D.e.symm (D.e v) ∧
      actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e (x,a)=V (t,y) ∧
      ∃f:ℝ×Ω→ℝ,f x=a ∧ ContDiffAt ℝ ∞ f x ∧ (∀ᶠ z in 𝓝 x,0<f z) ∧
        ∀ᶠ w:(ℝ×Ω)×ℝ in 𝓝 (x,a),∀q:H.outside,q.val=actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e w→
          (q∈G↔w.2=f w.1):=by
  classical
  intro u x δ dp
  obtain ⟨U,uo,uz,un,valid⟩:=the_fixed_joint_normal_exponential_of_the_chosen_periodic_arm_is_a_genuine_smooth_chart_and_is_pointwise_the_identity_on_both_signed_axes_including_their_angular_coordinates H J κ T y D
  let axis:=fun a:ℝ=>materialFiniteNormalPoint a 0 u
  have zeroAxis:axis 0=nativeArmOriginalCenter y:=by simp [axis,materialFiniteNormalPoint,nativeArmOriginalCenter,u]
  have ac:Continuous axis:=by dsimp only [axis,materialFiniteNormalPoint];fun_prop
  have nh:∀ᶠ a in 𝓝 (0:ℝ),axis a∈U:=ac.continuousAt.eventually (uo.mem_nhds (zeroAxis.symm ▸ uz))
  obtain ⟨η,ep,small⟩:=Metric.mem_nhds_iff.mp nh
  let m:=min δ η
  have mp:0<m:=lt_min dp ep
  obtain ⟨n,hn⟩:=exists_nat_gt ((t-Real.log m/κ)/T)
  have zt:t-Real.log m/κ<(n:ℝ)*T:=(div_lt_iff₀ tp).mp hn
  have zκ:(t-(n:ℝ)*T)*κ<Real.log m:=(lt_div_iff₀ kp).mp (by linarith : t-(n:ℝ)*T<Real.log m/κ)
  let a:=Real.exp (κ*(t-(n:ℝ)*T))
  have ap:0<a:=Real.exp_pos _
  have am:a<m:=by dsimp only [a];rw [←Real.exp_log mp];exact Real.exp_lt_exp.mpr (by linarith only [zκ,mul_comm κ (t-(n:ℝ)*T)])
  have inside:axis a∈U:=small (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ap];exact am.trans_le (min_le_right _ _))
  have ident (a':ℝ)(h:axis a'∈U):D.e (axis a')=axis a':=(valid _ h).2.2 (Or.inr (by change (materialFiniteNormalPoint a' 0 u) 1=0;exact (materialFiniteNormalPoint_reads a' 0 u).2.1))
  have f0:=ident a inside
  have every:∀ᶠ a' in 𝓝 a,D.e (axis a')=axis a':=by filter_upwards [ac.continuousAt.eventually (uo.mem_nhds inside)] with v hv;exact ident v hv
  have time:Real.log a/κ+(n:ℝ)*T=t:=by dsimp only [a];rw [Real.log_exp];field_simp [kp.ne'] <;> ring
  have back:(chartAt Ω y).symm u=y:=(chartAt Ω y).left_inv (mem_chart_source Ω y)
  have at0:actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e (x,a)=V (t,y):=by
    obtain ⟨a',b',u'⟩:=materialFiniteNormalPoint_reads a 0 u
    change J (κ*(D.e (materialFiniteNormalPoint a (0/a) u)) 0*(D.e (materialFiniteNormalPoint a (0/a) u)) 1/2) (Real.log ((D.e (materialFiniteNormalPoint a (0/a) u)) 0)/κ+(n:ℝ)*T,(chartAt Ω y).symm ((D.e (materialFiniteNormalPoint a (0/a) u)) 2,(D.e (materialFiniteNormalPoint a (0/a) u)) 3))=_
    rw [zero_div,show D.e (materialFiniteNormalPoint a 0 u)=materialFiniteNormalPoint a 0 u from f0,a',b',u',time,back]
    simpa only [mul_zero,zero_div] using j0 (t,y)
  refine ⟨n,ap,am.trans_le (min_le_left _ _),f0,un inside,(valid _ inside).1,(valid _ inside).2.1,at0,?_⟩
  obtain ⟨g,g0,gs,gr⟩:=the_true_signed_gaussian_inverse_and_transverse_cut_covector_at_a_finite_material_axis_mark_give_the_same_original_sections_unique_smooth_height_over_actual_radius_and_angle H G V J κ t y price j0 vs ρ rs zero read trans
  let wr:=fun (r:ℝ)(w:ℝ×Ω)=>J r (w.1,(chartAt Ω y).symm w.2)
  have old:∀ᶠ w:(ℝ×Ω)×ℝ in 𝓝 (x,Real.log a/κ+(n:ℝ)*T),∀q:H.outside,q.val=wr w.1.1 (w.2,w.1.2)→(q∈G↔w.2=g w.1):=by rw [time];exact gr
  exact the_finite_old_clock_root_written_in_its_same_axis_fixing_normal_exponential_has_a_unique_smooth_actual_axis_height_over_the_true_product_of_the_two_normal_legs_and_the_original_screen H.outside G wr κ ((n:ℝ)*T) a kp ap u D.e (valid _ inside).1 every g gs (g0.trans time.symm) old
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_fixed_completed_gaussian_reader_at_an_arbitrary_actual_finite_axis_mark_pays_its_positive_smooth_product_radius_height_at_every_requested_smallness_and_realizes_the_exact_old_finite_event
