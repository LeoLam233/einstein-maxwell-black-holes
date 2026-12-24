import C30RSeatEndsTheLocalNormalExponentialWritersOnOneActualPhysicalArmFormOneOriginalPositiveQuadrantAtlasAtEveryPairOfAngularLabelsOfItsSingleGlobalMaterialGaussianR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod3.RestHarmonic
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

def originalSignedAngularBoostInTheTrueMaterialPlane (up:Bool)(κ:ℝ)(P:ℝ×C→C)(i:C)(w:ℝ×E):E:=
 let e:=chartAt Y i
 let t:=orientedStationaryTime up w.1
 nativeArmNormalCoord i ((Real.exp (κ*t)*(w.2 0),Real.exp (-(κ*t))*(w.2 1)),P (t,e.symm (w.2 2,w.2 3)))

private theorem signedTimeSmooth (up:Bool):ContDiff ℝ ∞ (orientedStationaryTime up):=by
 cases up <;> first | exact contDiff_id | exact contDiff_id.neg

theorem the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(up:Bool)(κ:ℝ)(kp:κ≠0)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀y,P (0,y)=y)(i:C)(x:E)(target:(x 2,x 3)∈(chartAt Y i).target):
 let A:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 let X:=actualArmSpacetimeRead J κ i
 ContDiffAt ℝ ∞ A (0,x) ∧ A (0,x)=x ∧
 (0<x 0→0<x 1→(∀t:ℝ,J (κ*x 0*x 1/2) (Real.log (x 0)/κ+t,P (t,(chartAt Y i).symm (x 2,x 3)))=H.flow.eval (orientedStationaryTime up t) (X x))→
   ∀ᶠ t:ℝ in 𝓝 0,X (A (t,x))=H.flow.eval t (X x)):=by
 intro A X
 let e:=chartAt Y i
 let y:=e.symm (x 2,x 3)
 have ys:y∈e.source:=e.map_target target
 let t:ℝ×E→ℝ:=fun w=>orientedStationaryTime up w.1
 let z:ℝ×E→Y:=fun w=>(w.2 2,w.2 3)
 have ts:ContDiff ℝ ∞ t:=(signedTimeSmooth up).comp contDiff_fst
 have qs(j:Ix4):ContDiff ℝ ∞ (fun w:ℝ×E=>w.2 j):=(axisRead j).contDiff.comp contDiff_snd
 have zs:ContDiff ℝ ∞ z:=(qs 2).prodMk (qs 3)
 have ec:ContMDiffAt PC PC ∞ e.symm (z (0,x)):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds target)
 have t0:t (0,x)=0:=by cases up <;> simp [t,orientedStationaryTime]
 have reg:ContMDiffAt 𝓘(ℝ,ℝ×E) PC ∞ (fun w=>P (t w,e.symm (z w))) (0,x):=
   ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr ts.contDiffAt).prodMk (ec.comp _ (contMDiffAt_iff_contDiffAt.mpr zs.contDiffAt)))
 have yh:P (t (0,x),e.symm (z (0,x)))=y:=by rw[t0,id₀]
 have angular:ContDiffAt ℝ ∞ (fun w:ℝ×E=>e (P (t w,e.symm (z w)))) (0,x):=by
   have into:P (t (0,x),e.symm (z (0,x)))∈e.source:=yh.symm ▸ ys
   let zf:ℝ×E→C:=fun w=>P (t w,e.symm (z w))
   have er:ContMDiffAt PC PC ∞ e (zf (0,x)):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds into)
   have whole:ContMDiffAt 𝓘(ℝ,ℝ×E) PC ∞ (e∘zf) (0,x):=er.comp (0,x) (show ContMDiffAt 𝓘(ℝ,ℝ×E) PC ∞ zf (0,x) from reg)
   exact contMDiffAt_iff_contDiffAt.mp whole
 have tsκ:=contDiff_const (c:=κ) |>.mul ts
 have a0:ContDiff ℝ ∞ (fun w:ℝ×E=>Real.exp (κ*t w)*w.2 0):=(Real.contDiff_exp.comp tsκ).mul (qs 0)
 have a1:ContDiff ℝ ∞ (fun w:ℝ×E=>Real.exp (-(κ*t w))*w.2 1):=(Real.contDiff_exp.comp tsκ.neg).mul (qs 1)
 have az:A (0,x)=x:=by
   change nativeArmNormalCoord i ((Real.exp (κ*t (0,x))*x 0,Real.exp (-(κ*t (0,x)))*x 1),P (t (0,x),e.symm (z (0,x))))=x
   rw [yh,t0];ext j;fin_cases j <;> simp [nativeArmNormalCoord,eAxis,y,e.right_inv target,e]
 refine ⟨(((a0.contDiffAt.smul contDiffAt_const).add (a1.contDiffAt.smul contDiffAt_const)).add ((contDiffAt_fst.comp _ angular).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ angular).smul contDiffAt_const),az,?_⟩
 intro pa pb motion
 have near:∀ᶠ s:ℝ in 𝓝 0,P (orientedStationaryTime up s,y)∈e.source:=by
   have sm:ContinuousAt (fun s:ℝ=>P (orientedStationaryTime up s,y)) 0:=
     ps.continuous.continuousAt.comp (((signedTimeSmooth up).continuous.continuousAt).prodMk continuousAt_const)
   exact sm (by have z0:orientedStationaryTime up 0=0:=t0
                change e.source∈𝓝 (P (orientedStationaryTime up 0,y))
                rw [z0,id₀];exact e.open_source.mem_nhds ys)
 filter_upwards [near] with s h
 let u:=orientedStationaryTime up s
 let yy:=P (u,y)
 have ins:yy∈e.source:=h
 have data:=nativeArmNormalCoord_values i ((Real.exp (κ*u)*x 0,Real.exp (-(κ*u))*x 1),yy)
 change (A (s,x)) 0=Real.exp (κ*u)*x 0 ∧ (A (s,x)) 1=Real.exp (-(κ*u))*x 1 ∧ ((A (s,x)) 2,(A (s,x)) 3)=e yy at data
 have rad:κ*(Real.exp (κ*u)*x 0)*(Real.exp (-(κ*u))*x 1)/2=κ*x 0*x 1/2:=by
   rw[Real.exp_neg];field_simp [Real.exp_ne_zero] <;> ring
 have tim:Real.log (Real.exp (κ*u)*x 0)/κ=Real.log (x 0)/κ+u:=by
   rw[Real.log_mul (Real.exp_ne_zero _) pa.ne',Real.log_exp];field_simp [kp];ring
 have twin:orientedStationaryTime up u=s:=by cases up <;> simp [u,orientedStationaryTime]
 change J (κ*(A (s,x)) 0*(A (s,x)) 1/2) (Real.log ((A (s,x)) 0)/κ,e.symm ((A (s,x)) 2,(A (s,x)) 3))=_
 rw [data.1,data.2.1,data.2.2,e.left_inv ins,rad,tim]
 exact (motion u).trans (congrArg (fun t:ℝ=>H.flow.eval t (X x)) twin)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part
