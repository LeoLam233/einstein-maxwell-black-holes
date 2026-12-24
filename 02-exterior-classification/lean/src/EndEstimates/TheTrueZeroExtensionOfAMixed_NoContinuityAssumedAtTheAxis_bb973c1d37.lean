import C30RTod6PhysicalRegularFace

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Removability of the entire mixed parameter/spacetime jet. The frame is
allowed to include the deformation as its own independent coordinate. -/
theorem c30rTod6_the_single_physical_correction_on_a_real_parameter_and_spacetime_domain_is_jointly_smooth_when_its_true_mixed_words_have_a_quadratic_zero_at_the_axis
 {E ι:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Fintype ι]
 (axis:ι→E)(read:ι→(E→L[ℝ]ℝ))(frame:∀v:E,∑i:ι,(read i v) • axis i=v)
 (U V:Opens E)(f:E→ℝ)(smooth:ContDiffOn ℝ ∞ f (U⊓V:Opens E))
 (vanish:∀x∈U,x∉V→f x=0)
 (price:∀x∈U,x∉V→∀I:List ι,∃C≥0,∀ᶠ y in 𝓝 x,y∈V→
    |actualFaceAxisWord axis I f y|≤C*‖y-x‖^2):
 ContDiffOn ℝ ∞ f U:=by
 classical
 let W:=fun (I:List ι)(x:E)=>if x∈V then actualFaceAxisWord axis I f x else 0
 let A:=fun (I:List ι)(x:E)=>(∑i:ι,W (i::I) x • read i)
 have deriv (I:List ι)(x:E)(ux:x∈U):HasFDerivAt (W I) (A I x) x:=by
   by_cases vx:x∈V
   · have xv:x∈(U⊓V:Opens E):=⟨ux,vx⟩
     have sm:ContDiffAt ℝ ∞ (actualFaceAxisWord axis I f) x:=
       (actualFace_actualAxisWord_is_smooth axis I _ f smooth).contDiffAt ((U⊓V:Opens E).isOpen.mem_nhds xv)
     have loc:W I=ᶠ[𝓝 x]actualFaceAxisWord axis I f:=(V.isOpen.eventually_mem vx).mono (fun y hy=>if_pos hy)
     have eq:fderiv ℝ (actualFaceAxisWord axis I f) x=A I x:=by
       apply ContinuousLinearMap.ext
       intro v
       conv_lhs=>rw [←frame v,map_sum]
       unfold A
       rw [_root_.sum_apply]
       apply Finset.sum_congr rfl
       intro i _
       rw [map_smul,_root_.smul_apply]
       change read i v*fderiv ℝ (actualFaceAxisWord axis I f) x (axis i)=W (i::I) x*read i v
       simp only [W,if_pos vx,actualFaceAxisWord,mul_comm]
     have hd:=(sm.differentiableAt (by simp)).hasFDerivAt
     rw [eq] at hd
     exact hd.congr_of_eventuallyEq loc
   · have z:W I x=0:=if_neg vx
     have za:A I x=0:=by simp [A,W,vx]
     obtain ⟨C,cp,pr⟩:=price x ux vx I
     rw [za];apply actualGraph_quadratic_flat_has_zero_fderiv (W I) x C cp z
     filter_upwards [pr] with y hy
     by_cases vy:y∈V
     · simpa only [W,if_pos vy,Real.norm_eq_abs] using hy vy
     · simpa only [W,if_neg vy,norm_zero] using mul_nonneg cp (sq_nonneg ‖y-x‖)
 have all(n:ℕ):∀I:List ι,ContDiffOn ℝ (n:WithTop ENat) (W I) U:=by
   induction n with
   | zero=>exact fun I=>contDiffOn_zero.mpr (fun x hx=>(deriv I x hx).continuousAt.continuousWithinAt)
   | succ n ih=>
     intro I
     have ja:ContDiffOn ℝ (n:WithTop ENat) (A I) U:=by
       apply ContDiffOn.sum
       intro i _
       exact (ih (i::I)).smul contDiffOn_const
     have jd:ContDiffOn ℝ (n:WithTop ENat) (fderiv ℝ (W I)) U:=
       ja.congr (fun x hx=>(deriv I x hx).fderiv)
     rw [Nat.cast_succ]
     exact (contDiffOn_succ_iff_fderiv_of_isOpen U.isOpen).mpr
       ⟨fun x hx=>(deriv I x hx).differentiableAt.differentiableWithinAt,by simp,jd⟩
 have h:ContDiffOn ℝ ∞ (W []) U:=contDiffOn_infty.mpr (fun n=>all n [])
 apply h.congr
 intro x ux
 by_cases vx:x∈V
 · exact (if_pos vx : W [] x=actualFaceAxisWord axis [] f x).symm
 · exact (vanish x ux vx).trans (show W [] x=0 from if_neg vx).symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_single_physical_correction_on_a_real_parameter_and_spacetime_domain_is_jointly_smooth_when_its_true_mixed_words_have_a_quadratic_zero_at_the_axis
