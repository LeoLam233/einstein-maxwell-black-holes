import C30RSeatEndsTheSameSignedMaterialGaussianRoomPaysItsOwnCompactFundamentalSlabAndFullNoncompactTimeScaledWordEstimatesOnAnActualSmallerAngularDiskWithoutAnyAssumedDomainOrBoundR2
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_FACTOR_R6
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge EMClassification.Tod3.StationaryPrimitive
noncomputable section

/-- A unit change in log ρ at fixed t sends r to exp(2s)r and v to v+s/κ;
all other axes are the actual translations of the material chart. -/
def positiveMaterialScaledLine (κ:ℝ)(i:Ix4)(z:SpaceTimeModel)(s:ℝ):SpaceTimeModel:=
 if i=1 then z+(s/κ) • eAxis 0+(axisRead 1 z*(Real.exp (2*s)-1)) • eAxis 1
 else z+s • eAxis i

def positiveMaterialWord (κ m:ℝ):List Ix4→(SpaceTimeModel→ℝ)→SpaceTimeModel→ℝ
 | [],f=>f
 | i::I,f=>fun z=>deriv (fun s:ℝ=>(if i=1 then Real.exp (m*s) else 1)*positiveMaterialWord κ m I f (positiveMaterialScaledLine κ i z s)) 0

private def coeffStep (κ m:ℝ)(i:Ix4)(f:SpaceTimeModel→ℝ)(z:SpaceTimeModel):ℝ:=
 if i=1 then m*f z+κ⁻¹*chartPartial f z 0+2*axisRead 1 z*chartPartial f z 1
 else chartPartial f z i

private def coeffWord (κ m:ℝ):List Ix4→(SpaceTimeModel→ℝ)→SpaceTimeModel→ℝ
 | [],f=>f
 | i::I,f=>coeffStep κ m i (coeffWord κ m I f)

private theorem path_zero (κ:ℝ)(i:Ix4)(z:SpaceTimeModel): positiveMaterialScaledLine κ i z 0=z:=by
 by_cases h:i=1 <;> simp [positiveMaterialScaledLine,h]

private theorem path_jet(κ:ℝ)(i:Ix4)(z:SpaceTimeModel):
 HasDerivAt (positiveMaterialScaledLine κ i z)
 (if i=1 then κ⁻¹ • eAxis 0+(2*axisRead 1 z) • eAxis 1 else eAxis i) 0:=by
 by_cases h:i=1
 · simp only [h,positiveMaterialScaledLine,if_pos]
   have v:HasDerivAt (fun s:ℝ=>s/κ) (κ⁻¹) 0:=by
     simpa only [one_div] using ((hasDerivAt_id' (0:ℝ)).div_const κ)
   have r:HasDerivAt (fun s:ℝ=>axisRead 1 z*(Real.exp (2*s)-1)) (2*axisRead 1 z) 0:=by
     convert ((((hasDerivAt_id' (0:ℝ)).const_mul 2).exp.sub_const 1).const_mul (axisRead 1 z)) using 1 <;> simp <;>ring
   exact ((v.smul_const (eAxis 0)).const_add z).add (r.smul_const (eAxis 1))
 · rw [if_neg h]
   change HasDerivAt (fun s:ℝ=>if i=1 then _ else z+s • eAxis i) (eAxis i) 0
   simp only [if_neg h]
   simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (eAxis i)).const_add z)

private theorem same_material_step(κ m:ℝ)(i:Ix4)(f:SpaceTimeModel→ℝ)(z:SpaceTimeModel)
 (dv:DifferentiableAt ℝ f z):
 deriv (fun s:ℝ=>(if i=1 then Real.exp (m*s) else 1)*f (positiveMaterialScaledLine κ i z s)) 0=coeffStep κ m i f z:=by
 have derivf:=dv.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (path_jet κ i z) (path_zero κ i z).symm
 by_cases h:i=1
 · have w:HasDerivAt (fun s:ℝ=>Real.exp (m*s)) m 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul m).exp
   have eq:=(w.mul derivf).deriv
   change deriv ((fun s:ℝ=>Real.exp (m*s))*(f ∘ positiveMaterialScaledLine κ i z)) 0=_ at eq
   change deriv (fun s:ℝ=>(if i=1 then Real.exp (m*s) else 1)*f (positiveMaterialScaledLine κ i z s)) 0=_
   simp only [h,if_pos,coeffStep]
   simpa only [Pi.mul_def,Function.comp_def,h,if_pos,Function.comp_apply,path_zero,mul_zero,Real.exp_zero,one_mul,map_add,map_smul,smul_eq_mul,chartPartial,add_assoc] using eq
 · simp only [coeffStep,if_neg h,one_mul]
   simpa only [Function.comp_def,if_neg h,Function.comp_apply,chartPartial] using derivf.deriv

private theorem genuine_material_word_is_smooth_periodic_and_exact
 (κ m P:ℝ)(O:Set SpaceTimeModel)(op:IsOpen O)
 (t:∀x∈O,x+P • eAxis 0∈O)(f:SpaceTimeModel→ℝ)(fc:ContDiffOn ℝ ∞ f O)
 (fp:∀x∈O,f (x+P • eAxis 0)=f x)(I:List Ix4):
 ContDiffOn ℝ ∞ (coeffWord κ m I f) O ∧
 (∀x∈O,coeffWord κ m I f (x+P • eAxis 0)=coeffWord κ m I f x) ∧
 EqOn (positiveMaterialWord κ m I f) (coeffWord κ m I f) O:=by
 induction I with
 | nil=>exact ⟨fc,fp,fun _ _=>rfl⟩
 | cons i I ih=>
   let g:=coeffWord κ m I f
   obtain ⟨gc,gp,match'⟩:=ih
   have gd(k:Ix4):ContDiffOn ℝ ∞ (fun z=>chartPartial g z k) O:=gnc_actual_smooth_partial_on_open g O op gc k
   have gr:ContDiffOn ℝ ∞ (fun x=>axisRead 1 x) O:=(axisRead 1).contDiff.contDiffOn
   have per(k:Ix4)(x)(ox:x∈O):chartPartial g (x+P • eAxis 0) k=chartPartial g x k:=
     gnc_actual_periodic_physical_partial_same_translation g O op gc P gp x ox (t x ox) k
   refine ⟨?_,?_,?_⟩
   · by_cases h:i=1
     · simp only [coeffWord,coeffStep,h,if_pos]
       exact ((contDiffOn_const.mul gc).add (contDiffOn_const.mul (gd 0))).add ((contDiffOn_const.mul gr).mul (gd 1))
     · change ContDiffOn ℝ ∞ (fun z=>if i=1 then _ else chartPartial g z i) O
       simpa only [if_neg h] using gd i
   · intro x ox
     have rr:axisRead 1 (x+P • eAxis 0)=axisRead 1 x:=by simp [map_add,map_smul,axisRead,eAxis]
     by_cases h:i=1
     · change coeffStep κ m i g (x+P • eAxis 0)=coeffStep κ m i g x
       have pg : g (x+P • eAxis 0)=g x := gp x ox
       simp only [coeffStep,if_pos h,pg,per 0 x ox,per 1 x ox,rr]
     · change coeffStep κ m i g (x+P • eAxis 0)=coeffStep κ m i g x
       simpa only [coeffStep,if_neg h] using per i x ox
   · intro x ox
     have zero:=path_zero κ i x
     have nb:∀ᶠ s:ℝ in 𝓝 0,positiveMaterialScaledLine κ i x s∈O:=
       (path_jet κ i x).continuousAt.tendsto.eventually (op.mem_nhds (zero.symm ▸ ox))
     have eq:(fun s:ℝ=>(if i=1 then Real.exp (m*s) else 1)*positiveMaterialWord κ m I f (positiveMaterialScaledLine κ i x s))=ᶠ[𝓝 0]
       (fun s:ℝ=>(if i=1 then Real.exp (m*s) else 1)*g (positiveMaterialScaledLine κ i x s)):=by
         filter_upwards [nb] with s hs using congrArg (fun v=>(if i=1 then Real.exp (m*s) else 1)*v) (match' hs)
     exact eq.deriv_eq.trans (same_material_step κ m i g x ((gc.contDiffAt (op.mem_nhds ox)).differentiableAt (by simp)))

theorem all_true_log_radial_time_and_angular_derivatives_preserve_any_fixed_power_of_the_material_radius_on_the_original_positive_gravity_collar
 (κ m δ P:ℝ)(dp:0<δ)(pp:0<P)(O:Set (ℝ×ℝ))(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O):
 let K:=actualSingleNullCollarRead
 let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 ∃w>0,∃d>0,Metric.closedBall b d⊆O ∧
 ∀f:SpaceTimeModel→ℝ,ContDiffOn ℝ ∞ f W→(∀z∈W,f (z+P • eAxis 0)=f z)→∀I:List Ix4,∃B≥0,
 ∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→
 |positiveMaterialWord κ m I f z|≤B:=by
 intro K W
 obtain ⟨w,wp,d,dd,inO,bounds,_⟩:=the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times δ P dp pp O oo b bo
 let w':=min w δ
 refine ⟨w',lt_min wp dp,d,dd,inO,?_⟩
 intro f fc fp I
 have wo:IsOpen W:=(isOpen_Ioo.prod (isOpen_univ.prod oo)).preimage K.continuous
 obtain ⟨ax,_,_,_⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart δ dp ((univ:Set ℝ)×ˢO) (isOpen_univ.prod oo)
 have kt(z:SpaceTimeModel)(t:ℝ):K (z+t • eAxis 0)=((K z).1,(K z).2.1+t,(K z).2.2):=by
    rw [map_add,map_smul,ax];ext <;> simp [smul_eq_mul]
 have wt:∀x∈W,x+P • eAxis 0∈W:=by
   intro x ox
   change K (x+P • eAxis 0)∈(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO));rw [kt];exact ⟨ox.1,mem_univ _,ox.2.2⟩
 obtain ⟨gc,gp,eq⟩:=genuine_material_word_is_smooth_periodic_and_exact κ m P W wo wt f fc fp I
 obtain ⟨B,price⟩:=bounds (coeffWord κ m I f) gc.continuousOn gp
 refine ⟨|B|,abs_nonneg B,?_⟩
 intro z rz bz
 have wz:z∈W:=⟨⟨(neg_lt_zero.mpr dp).trans rz.1,rz.2.trans_le (min_le_right _ _)⟩,mem_univ _,inO (Metric.ball_subset_closedBall bz)⟩
 rw [eq wz]
 exact (price z ⟨⟨(neg_lt_zero.mpr wp).trans rz.1,rz.2.trans_le (min_le_left _ _)⟩,mem_univ _,bz⟩).trans (le_abs_self B)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_true_log_radial_time_and_angular_derivatives_preserve_any_fixed_power_of_the_material_radius_on_the_original_positive_gravity_collar
