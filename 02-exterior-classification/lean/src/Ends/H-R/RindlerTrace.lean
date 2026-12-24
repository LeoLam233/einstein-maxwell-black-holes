import C30RSeatEndsCornerNormalModel
import TOD6_OTHER_END_ACTUAL_C30R_REAL_SIGNED_NULL_COLLAR_COORDINATES_HAVE_SMOOTH_ACTUAL_PULLBACK_AND_THE_EXACT_PHYSICAL_FOUR_BY_FOUR_BILINEAR_READING_R4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem lorentzNullPairBlock {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)(K N:SpaceTimeModel)(D:Y→L[ℝ]SpaceTimeModel)
    (symm:∀u v,g u v=g v u)(kk:g K K=0)(nn:g N N=0)
    (sz:∀u:Y,g (D u) K=0 ∧ g (D u) N=0)
    (a b:ℝ×ℝ×Y):
    let L:=fun v:ℝ×ℝ×Y=>(v.2.1+v.1) • K+(v.2.1-v.1) • N+D v.2.2
    g (L a) (L b)=(2*g K N)*(-(a.1*b.1)+a.2.1*b.2.1)+g (D a.2.2) (D b.2.2) := by
  intro L
  have sk(q:ℝ)(v w:SpaceTimeModel):g (q • v) w=q*g v w:=congrArg (fun f:SpaceTimeModel→L[ℝ]ℝ=>f w) (g.map_smul q v)
  have add(v w t:SpaceTimeModel):g (v+w) t=g v t+g w t:=congrArg (fun f:SpaceTimeModel→L[ℝ]ℝ=>f t) (g.map_add v w)
  have nk:g N K=g K N:=symm _ _
  have rk(v:Y):g K (D v)=0:=(symm _ _).trans (sz v).1
  have rn(v:Y):g N (D v)=0:=(symm _ _).trans (sz v).2
  simp only [L,add,sk,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,kk,nn,nk,rk,rn,(sz _).1,(sz _).2]
  ring

def materialRindlerToNull (Y:Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (ℝ×ℝ×Y)→L[ℝ](ℝ×ℝ×Y) :=
  let t:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
  let snd:=ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)
  let x:=(ContinuousLinearMap.fst ℝ ℝ Y).comp snd
  let y:=(ContinuousLinearMap.snd ℝ ℝ Y).comp snd
  (x+t).prod ((x-t).prod y)

theorem materialRindlerToNull_bijective (Y:Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]:
    Bijective (materialRindlerToNull Y) := by
  constructor
  · rintro ⟨t,r,y⟩ ⟨s,q,x⟩ h
    change (r+t,r-t,y)=(q+s,q-s,x) at h
    have h₁:=congrArg (fun v:ℝ×ℝ×Y=>v.1) h
    have h₂:=congrArg (fun v:ℝ×ℝ×Y=>v.2.1) h
    have h₃:=congrArg (fun v:ℝ×ℝ×Y=>v.2.2) h
    change r+t=q+s at h₁
    change r-t=q-s at h₂
    exact Prod.ext (by linarith) (Prod.ext (by linarith) h₃)
  · rintro ⟨u,v,y⟩
    refine ⟨((u-v)/2,(u+v)/2,y),?_⟩
    change ((u+v)/2+(u-v)/2,(u+v)/2-(u-v)/2,y)=(u,v,y)
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- The pulled-back *physical* metric in Rindler Cartesian variables of the
original bi-normal exponential has the exact lip trace diag(-C,C,γ).
No frequency, zero-section metric, smooth Jacobian, or already normalized
normal legs are supplied. The two angular slots are the actual induced lip
metric. The statement returns both a genuine inverse and finite-order
open regularity (for each prescribed natural order). -/
theorem registered_original_corner_bi_exponential_has_exact_positive_Rindler_lip_metric_and_native_inverse
    {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l) :
    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let E:=ℝ×ℝ×Y
    let Q:=A.room.actualAngularLipImmersion;let J:=e∘Q
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
    let G:=chartB (coordTensor H.g p)
    let B:=fun z:E=>Q z.2.2
    let v:=fun z:E=>chartBackward p (B z) (z.1 • ((1:ℝ) • k true z.2.2)+z.2.1 • ((1:ℝ) • k false z.2.2))
    let F:=fun z:E=>H.actualExpBase (B z,v z)
    let T:=materialRindlerToNull Y;let f:=e∘F∘T
    ∀ᶠ y:Y in 𝓝 0,let z:E:=(0,0,y)
      ∃(U:OpenPartialHomeomorph E SpaceTimeModel)(C:ℝ),z∈U.source ∧
        (∀x:E,U x=f x) ∧ U z=J y ∧ U.symm (J y)=z ∧ 0<C ∧
        ContDiffAt ℝ ∞ f z ∧
        (∀u w:E,G (f z) (fderiv ℝ f z u) (fderiv ℝ f z w)
           =C*(-(u.1*w.1)+u.2.1*w.2.1)+G (J y) (fderiv ℝ J y u.2.2) (fderiv ℝ J y w.2.2)) ∧
        (∀n:ℕ,∀ᶠ x:E in 𝓝 z,ContDiffAt ℝ n f x) := by
  classical
  intro p e Y E Q J k G B v F T f
  filter_upwards [A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood,
    A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges] with y fr fe
  intro z
  obtain ⟨base,reg,rows,_,U,own,target,real,back,_,_,_⟩:=fe (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  let D:=fderiv ℝ J y
  let K:=k true y;let N:=k false y
  have eq:(fun x:E=>U x)=e∘F := by
    funext x
    exact real x
  have Eqbase:(e∘F) z=J y:=congrArg e base
  have smooth:ContDiffAt ℝ ∞ (e∘F) z:=reg
  have jac(u:E):fderiv ℝ (e∘F) z u=u.1 • K+u.2.1 • N+D u.2.2:=by
    have h := rows u
    change fderiv ℝ (e∘F) z u=u.1 • ((1:ℝ) • K)+u.2.1 • ((1:ℝ) • N)+D u.2.2 at h
    simpa only [one_smul] using h
  have tz:T z=z:=by change (0+(0:ℝ),0-(0:ℝ),y)=_;simp [z]
  let L:E≃L[ℝ]E := (LinearEquiv.ofBijective T.toLinearMap (materialRindlerToNull_bijective Y)).toContinuousLinearEquiv
  let chart:=L.toHomeomorph.toOpenPartialHomeomorph.trans U
  have cval(w:E):chart w=f w:=congrArg (fun m:E→SpaceTimeModel=>m (T w)) eq
  have src:z∈chart.source:=by
    refine ⟨by trivial,?_⟩
    change T z∈U.source
    rw [tz];exact own
  have atz:chart z=J y:=(cval z).trans (by change (e∘F) (T z)=J y;rw [tz,Eqbase])
  have fs:ContDiffAt ℝ ∞ f z:=(show ContDiffAt ℝ ∞ (e∘F) (T z) from tz.symm ▸ smooth).comp z T.contDiff.contDiffAt
  have chain(u:E):fderiv ℝ f z u=(u.2.1+u.1) • K+(u.2.1-u.1) • N+D u.2.2 := by
    have h:T z=z:=tz
    have lin:fderiv ℝ T z=T:=T.hasFDerivAt.fderiv
    change fderiv ℝ ((e∘F)∘T) z u=_
    rw [fderiv_comp z (show DifferentiableAt ℝ (e∘F) (T z) from h.symm ▸ smooth.differentiableAt (by simp)) T.differentiableAt,lin,h]
    exact jac (T u)
  let g:=G (J y)
  have kk:g K K=0:=(fr.2.2.1 true).2.1
  have nn:g N N=0:=(fr.2.2.1 false).2.1
  have kn:0<g K N:=fr.2.2.2.1
  have sc(u:Y):g (D u) K=0 ∧ g (D u) N=0:=⟨(fr.2.2.1 true).2.2 u,(fr.2.2.1 false).2.2 u⟩
  have sy(u w:SpaceTimeModel):g u w=g w u:=chartB_symm H.g H.lorentz p (J y) u w
  refine ⟨chart,2*g K N,src,cval,atz,?_,mul_pos (by norm_num) kn,fs,?_,?_⟩
  · rw [←atz];exact chart.left_inv src
  · intro u w
    have fz:f z=J y:=(cval z).symm.trans atz
    rw [fz,chain,chain]
    exact lorentzNullPairBlock g K N D sy kk nn sc u w
  · intro n
    exact (fs.of_le (by simp : (n:WithTop ENat)≤∞)).eventually (by simp)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.registered_original_corner_bi_exponential_has_exact_positive_Rindler_lip_metric_and_native_inverse
