import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import TOD6_OTHER_END_ACTUAL_IN_A_TRUE_LORENTZ_SCREEN_EVERY_NULL_ORTHOGONAL_VECTOR_IS_THE_SAME_RADICAL_LINE_AND_ITS_CURVATURE_COEFFICIENT_TRANSFERS_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_POSITIVE_NULL_PAIR_FIXES_THE_OTHER_NORMAL_SCALE_AND_THE_TRUE_STATIONARY_MAP_ACTS_RECIPROCALLY_AFTER_THIS_PHYSICAL_NORMALIZATION_R7
open Set Filter Function
open scoped BigOperators Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Compare the normal frame actually read from an attained signed
completion with the true original corner frame. No transition matrix nor
null-line coincidence is supplied. One physical mixed pairing computes the
whole transition (including its sign) from the shared return. -/
theorem two_normal_pairs_of_the_same_actual_fixed_stationary_spacetime_mark_with_the_same_reciprocal_hyperbolic_eigenvalues_are_related_by_the_single_ratio_read_by_the_original_metric
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(s a:ℝ)(fixed:H.flow.eval s p=p)(gain:1<a)
    (k l u v:TVec p)(kl:H.g p k l=1/2)(uv:H.g p u v=1/2)
    (ek:H.framePush s p k=a • k)(el:H.framePush s p l=a⁻¹ • l)
    (eu:H.framePush s p u=a • u)(ev:H.framePush s p v=a⁻¹ • v):
    let r:=2*H.g p u l
    r≠0 ∧ u=r • k ∧ v=r⁻¹ • l ∧
      ∀w:TVec p,H.g p k w≠0→(0<r ↔ 0<(H.g p u w)*(H.g p k w)):=by
  classical
  intro r
  let B:=H.g p
  obtain ⟨E,lor⟩:=H.lorentz p
  have sy(x y:TVec p):B x y=B y x:=by
    change H.g p x y=H.g p y x
    rw [lor x y,lor y x];simp only [mul_comm]
  have lB (c:ℝ)(x y:TVec p): B (c • x) y=c*B x y:=
    congrArg (fun f:TVec p→L[ℝ]ℝ=>f y) (B.map_smul c x)
  have rB (c:ℝ)(x y:TVec p): B x (c • y)=c*B x y:=(B x).map_smul c y
  have ortho(c:ℝ)(nc:c*c≠1)(x y:TVec p)(ex:H.framePush s p x=c • x)(ey:H.framePush s p y=c • y):B x y=0:=by
    have q:H.g p (H.framePush s p x) (H.framePush s p y)=H.g p x y:=by
      calc
        _=H.g (H.flow.eval s p) (H.framePush s p x) (H.framePush s p y):=by rw [fixed]
        _=_:=H.framePush_pair s p x y
    change B (H.framePush s p x) (H.framePush s p y)=B x y at q
    rw [ex,ey,lB,rB] at q
    have h:(c*c-1)*B x y=0:=by nlinarith only [q]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr nc)
  have a0:0<a:=lt_trans zero_lt_one gain
  have na:a*a≠1:=ne_of_gt (by nlinarith [mul_pos (sub_pos.mpr gain) (add_pos a0 zero_lt_one)])
  have ia:0<a⁻¹:=inv_pos.mpr a0
  have small:a⁻¹<1:=inv_lt_one_of_one_lt₀ gain
  have ni:a⁻¹*a⁻¹≠1:=ne_of_lt (by nlinarith [mul_pos (sub_pos.mpr small) (add_pos ia zero_lt_one)])
  have kn:=ortho a na k k ek ek
  have ln:=ortho a⁻¹ ni l l el el
  have un:=ortho a na u u eu eu
  have vn:=ortho a⁻¹ ni v v ev ev
  have nkl:B k l≠0:=by change H.g p k l≠0;rw [kl];norm_num
  have nlk:B l k≠0:=by rw [sy l k];exact nkl
  obtain ⟨X,Y,screen⟩:=horizon_lightScreen_from_written_Lorentz_frame B E lor k
  obtain ⟨X',Y',screen'⟩:=horizon_lightScreen_from_written_Lorentz_frame B E lor l
  obtain ⟨c,hc⟩:=other_end_actual_lorentz_radical_retains_its_actual_multiple B k X Y u screen sy kn nkl (ortho a na k u ek eu) un
  obtain ⟨d,hd⟩:=other_end_actual_lorentz_radical_retains_its_actual_multiple B l X' Y' v screen' sy ln nlk (ortho a⁻¹ ni l v el ev) vn
  have kval:B k l=1/2:=kl
  have uval:B u v=1/2:=uv
  have row (w:TVec p):B u w=c*B k w:=
    (congrArg (fun x:TVec p=>B x w) hc).trans (lB _ _ _)
  have col:B k v=d*B k l:=(congrArg (B k) hd).trans (rB _ _ _)
  have cr:r=c:=by change 2*B u l=c;rw [row,kval];ring
  have cd:c*d=1:=by rw [row,col,kval] at uval;nlinarith only [uval]
  have cn:c≠0:=fun co=>by simp [co] at cd
  have dr:d=c⁻¹:=by apply mul_left_cancel₀ cn;rw [cd,mul_inv_cancel₀ cn]
  refine ⟨cr.trans_ne cn,hc.trans (congrArg (fun x:ℝ=>x • k) cr.symm),?_,?_⟩
  · rw [cr,←dr];exact hd
  · intro w h
    change 0<r ↔ 0<B u w*B k w
    rw [cr,row]
    have pos:0<(B k w)^2:=sq_pos_of_ne_zero h
    rw [show c*(B k w)*(B k w)=c*(B k w)^2 by ring]
    exact (mul_pos_iff_of_pos_right pos).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.two_normal_pairs_of_the_same_actual_fixed_stationary_spacetime_mark_with_the_same_reciprocal_hyperbolic_eigenvalues_are_related_by_the_single_ratio_read_by_the_original_metric
