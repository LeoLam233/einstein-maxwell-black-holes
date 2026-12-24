import C30RSeatEndsTheUnboundedTrueOriginalStationaryClockOnAFixedPositiveInvariantProductIsForcedByItsUniformSmallTimeGermAsLongAsTheTwoActualEndpointsRemainInTheSameNormalTubeR3
import C30RSeatEndsTheContinuousAngularNormalizationOfOneActualCompactMaterialTubeGivesACommonPositiveReferenceWidthAndAnExactOriginalBoostOnEveryFibreOfItsOwnBalancedZeroTimeCutR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
local notation "Ω" => (ℝ×ℝ)
/-- The true property is allowed to be one-sided on the normal axes;
compactness is applied to the full joint neighbourhood around each marked
zero, and gives a single square on the actual positive component. -/
theorem the_joint_positive_germs_at_every_point_of_a_compact_marked_zero_plane_hold_on_one_common_positive_square
    {C:Type*}[TopologicalSpace C][CompactSpace C](p:Ω×C→Prop)
    (loc:∀y:C,∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→p z):
    ∃a>0,∀n∈truePositiveNormalSquare a,∀y,p (n,y):=by
  let S:Set (Ω×C):={z|0<z.1.1→0<z.1.2→p z}
  have whole:({0}:Set Ω)×ˢ(univ:Set C)⊆interior S:=by
    rintro ⟨n,y⟩ ⟨h,-⟩
    obtain rfl:n=0:=h
    exact mem_interior_iff_mem_nhds.mpr (loc y)
  obtain ⟨I,V,io,_,iz,vy,k⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior whole
  obtain ⟨a,ap,h⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds (iz (mem_singleton (0:Ω))))
  refine ⟨a,ap,?_⟩
  intro n hn y
  have ib:n∈Metric.ball (0:Ω) a:=by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos hn.1.1,abs_of_pos hn.2.1] using And.intro hn.1.2 hn.2.2
  have z:(n,y)∈S:=interior_subset (k ⟨h ib,vy (mem_univ y)⟩)
  exact z hn.1.1 hn.2.1

/-- Exponential normalization only reweights the two old normal legs
reciprocally. The resulting actual zero-time event and its moving angular
label are retained. No compactness or boundedness of the cut CLOCK enters. -/
theorem the_same_measured_angular_normalization_and_the_joint_physical_germs_recover_every_positive_normal_event_as_the_exact_original_translate_of_its_own_balanced_zero_time_point
    {C M:Type*}[TopologicalSpace C][CompactSpace C][TopologicalSpace M][T2Space M]
    (φ:StationaryFlow M)(P:StationaryFlow C)(f:Ω×C→M)(g:ℝ→C→ℝ)(κ:ℝ)(kp:0<κ)
    (w:C→ℝ)(wc:Continuous w)(law:∀s y,g s y*Real.exp (w (P.eval s y)-w y)=Real.exp (κ*s))
    (fc:∀p,Continuous (fun s:ℝ=>φ.eval s p))(pc:∀y,Continuous (fun s:ℝ=>P.eval s y))
    (phys:∀y,∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→ContinuousAt f z)
    (motion:∀(s:ℝ)(y:C),∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→φ.eval s (f z)=f ((g s z.2*z.1.1,z.1.2/g s z.2),P.eval s z.2)):
    let price:=fun y:C=>Real.exp (-w y)
    let G:=fun z:Ω×C=>f (trueNormalFibreMove (price z.2) z.1,z.2)
    ∃d>0,(∀n∈truePositiveNormalSquare d,∀y,ContinuousAt G (n,y)) ∧
      (∀s,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
        φ.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,P.eval s y)) ∧
      ∀n∈truePositiveNormalSquare d,∀y:C,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
        0<r ∧ r<d ∧ G (n,y)=φ.eval t (G ((r,r),P.eval (-t) y)):=by
  intro price G
  have pp(y:C):0<price y:=Real.exp_pos _
  have priceC:Continuous price:=Real.continuous_exp.comp wc.neg
  let m:=fun z:Ω×C=>(trueNormalFibreMove (price z.2) z.1,z.2)
  have mc:Continuous m:=by
    exact (((priceC.comp continuous_snd).mul (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).div (priceC.comp continuous_snd) (fun z=>(pp z.2).ne'))).prodMk continuous_snd
  have lin(y:C):m (0,y)=(0,y):=by simp [m,trueNormalFibreMove]
  have tend(y:C):Tendsto m (𝓝 (0,y)) (𝓝 (0,y)):=by simpa only [lin] using mc.tendsto (0,y)
  have pcg(y:C):∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→ContinuousAt G z:=by
    filter_upwards [(tend y).eventually (phys y)] with z hz p q
    exact (hz (mul_pos (pp _) p) (div_pos q (pp _))).comp (f:=m) mc.continuousAt
  have amount(s:ℝ)(y:C):g s y*price y=price (P.eval s y)*Real.exp (κ*s):=by
    rw [←law s y];dsimp only [price]
    rw [Real.exp_sub,Real.exp_neg,Real.exp_neg]
    field_simp [Real.exp_ne_zero] <;> ring
  have old(s:ℝ)(y:C):∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→φ.eval s (G z)=G (clockedOriginalNormalMove κ s z.1,P.eval s z.2):=by
    filter_upwards [(tend y).eventually (motion s y)] with z hz p q
    have eq:trueNormalFibreMove (g s z.2) ((m z).1)=trueNormalFibreMove (price (P.eval s z.2)) (clockedOriginalNormalMove κ s z.1):=by
      apply Prod.ext
      · change g s z.2*(price z.2*z.1.1)=price (P.eval s z.2)*(Real.exp (κ*s)*z.1.1)
        rw [←mul_assoc,amount,mul_assoc]
      · change z.1.2/price z.2/g s z.2=(Real.exp (-(κ*s))*z.1.2)/price (P.eval s z.2)
        rw [Real.exp_neg,mul_comm (Real.exp (κ*s))⁻¹,←div_eq_mul_inv,div_div,div_div,mul_comm (price z.2) (g s z.2),amount,mul_comm (price (P.eval s z.2)) (Real.exp (κ*s))]
    exact (hz (mul_pos (pp _) p) (div_pos q (pp _))).trans (congrArg (fun n:Ω=>f (n,P.eval s z.2)) eq)
  obtain ⟨ε,ep,cp⟩:=the_joint_positive_germs_at_every_point_of_a_compact_marked_zero_plane_hold_on_one_common_positive_square (fun z=>ContinuousAt G z) pcg
  have each(s:ℝ):∃a>0,∀n∈truePositiveNormalSquare a,∀y,φ.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,P.eval s y):=
    the_joint_positive_germs_at_every_point_of_a_compact_marked_zero_plane_hold_on_one_common_positive_square (fun z=>φ.eval s (G z)=G (clockedOriginalNormalMove κ s z.1,P.eval s z.2)) (old s)
  obtain ⟨d,dp,h,hp,de,short⟩:=fixed_finite_boost_times_of_the_same_continuous_original_normal_reader_give_a_common_short_time_interval_on_one_smaller_true_positive_tube φ P G κ ε ep cp fc pc each
  exact ⟨d,dp,fun n hn=>cp n ⟨⟨hn.1.1,hn.1.2.trans_le de⟩,⟨hn.2.1,hn.2.2.trans_le de⟩⟩,
    a_uniform_short_physical_boost_law_in_one_fixed_positive_rectangle_gives_the_same_original_stationary_action_at_every_time_whose_two_ends_lie_in_that_rectangle φ P G κ d h hp short,
    every_positive_normal_event_in_the_common_small_open_tube_is_the_stationary_translate_of_its_own_balanced_reference_point_with_the_exact_product_radius φ P G κ d h kp hp short⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_measured_angular_normalization_and_the_joint_physical_germs_recover_every_positive_normal_event_as_the_exact_original_translate_of_its_own_balanced_zero_time_point
