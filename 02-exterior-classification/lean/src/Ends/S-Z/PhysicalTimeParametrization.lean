import C30RSeatEndsOnePhysicalAngularMotion
import C30RSeatEndsSmoothFibreCoordinates
import C30RSeatEndsTransportedMaterialImmersion
import C30RSeatEndsStationaryNullTangent
import RAY_ACTUAL_FLIGHT_PHYSICAL_JET_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- Pass to the actual complete material-clock coordinates. The original
geodesic event is smooth and immersed on all `ℝ×C`; its clock derivative is
the positive reciprocal affine clock price times the actual geodesic
velocity. The bilinear form has exactly the original angular rows, and
the true stationary motion is translation plus the original angle motion. -/
theorem the_actual_smooth_inverse_material_clock_gives_an_entire_immersed_time_parametrization_with_its_original_light_speed_metric_and_stationary_action
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(e:ℝ→ℝ)(P:ℝ→X→X)(G:ℝ→ℝ×X→ℝ×X)
    (L:X→M×SpaceTimeModel)(U K:ℝ×X→ℝ)(Ω:Set (ℝ×X)):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I
    let J:=fun w:ℝ×X=>(H.originalCenteredAffinePhase (L w.2) w.1).1
    let Z:=fun w:ℝ×X=>(K w,w.2);let V:=J∘Z;let γ:=H.actualOrdinarySectionForm (fun y=>(L y).1)
    (∀w∈Ω,ContMDiffAt A STModel ∞ J w ∧ Injective (mfderiv A STModel J w))→
    (∀w∈Ω,∀a b:ℝ×(ℝ×ℝ),H.g (J w) (mfderiv A STModel J w a) (mfderiv A STModel J w b)=γ w.2 a.2 b.2)→
    (∀t w,w∈Ω→G t w∈Ω ∧ (G t w).2=P t w.2 ∧ J (G t w)=H.flow.eval (e t) (J w) ∧ U (G t w)=U w+t)→
    (∀w∈Ω,w.1∈H.originalCenteredAffineDomain (L w.2))→
    (∀w∈Ω,ContMDiffAt A RModel ∞ U w)→
    (∀y r,(r,y)∈Ω→∃c>0,HasDerivAt (fun b:ℝ=>U (b,y)) c r)→
    ContMDiff A RModel ∞ K→(∀w,Z w∈Ω ∧ U (Z w)=w.1)→
    (∀w∈Ω,K (U w,w.2)=w.1)→
    ContMDiff A STModel ∞ V ∧ (∀w,Injective (mfderiv A STModel V w)) ∧
    (∀w,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (mfderiv A STModel V w a) (mfderiv A STModel V w b)=γ w.2 a.2 b.2) ∧
    (∀s w,V (w.1+s,P s w.2)=H.flow.eval (e s) (V w)) ∧
    ∀t y,∃a>0,HasDerivAt (fun u:ℝ=>K (u,y)) a t ∧
      velocity (fun u:ℝ=>V (u,y)) t = a • (H.originalCenteredAffinePhase (L y) (K (t,y))).2:=by
  intro I A J Z V γ jgeo metric action affine smoothU ur smoothK init back
  have zs:ContMDiff A A ∞ Z:=smoothK.prodMk contMDiff_snd
  let D:=fun z:ℝ×X=>(U z,z.2)
  have inv:D∘Z=id:=funext (fun w=>Prod.ext (init w).2 rfl)
  have vs:ContMDiff A STModel ∞ V:=fun w=>(jgeo _ (init w).1).1.comp w zs.contMDiffAt
  have zj(w:ℝ×X):Injective (mfderiv A A Z w):=by
    have ds:ContMDiffAt A A ∞ D (Z w):=(smoothU _ (init w).1).prodMk contMDiffAt_snd
    have eq:mfderiv A A (D∘Z) w=mfderiv A A id w:=by rw [inv]
    rw [mfderiv_comp w (ds.mdifferentiableAt (by decide)) (zs.mdifferentiable (by decide) w),mfderiv_id] at eq
    intro v u h
    have idr(b:TangentSpace A w):mfderiv A A D (Z w) (mfderiv A A Z w b)=b:=DFunLike.congr_fun eq b
    exact (idr v).symm.trans ((congrArg (mfderiv A A D (Z w)) h).trans (idr u))
  have dj(w:ℝ×X):mfderiv A STModel V w=(mfderiv A STModel J (Z w)).comp (mfderiv A A Z w):=
    mfderiv_comp w ((jgeo _ (init w).1).1.mdifferentiableAt (by decide)) (zs.mdifferentiable (by decide) w)
  have snd(w:ℝ×X)(b:ℝ×(ℝ×ℝ)):(mfderiv A A Z w b).2=b.2:=by
    change ((mfderiv A A (fun z:ℝ×X=>(K z,Prod.snd z)) w) b).2=b.2
    rw [mfderiv_prodMk (smoothK.mdifferentiable (by decide) w) mdifferentiableAt_snd,mfderiv_snd];rfl
  refine ⟨vs,?_,?_,?_,?_⟩
  · intro w;rw [dj]; exact (jgeo _ (init w).1).2.comp (zj w)
  · intro w a b
    have h:=metric (Z w) (init w).1 (mfderiv A A Z w a) (mfderiv A A Z w b)
    rw [snd,snd] at h
    rw [dj];exact h
  · intro s w
    obtain ⟨zΩ,py,jour,clock⟩:=action s _ (init w).1
    have t:U (G s (Z w))=w.1+s:=clock.trans (congrArg (fun a:ℝ=>a+s) (init w).2)
    have θ:(G s (Z w)).2=P s w.2:=py
    have pos:=back _ zΩ
    rw [t,θ] at pos
    have idz:Z (w.1+s,P s w.2)=G s (Z w):=Prod.ext pos θ.symm
    change J (Z (w.1+s,P s w.2))=_
    rw [idz];exact jour
  · intro t y
    let f:=fun u:ℝ=>K (u,y)
    let r:=f t
    have ks:ContMDiff RModel RModel ∞ f:=smoothK.comp (contMDiff_id.prodMk contMDiff_const)
    have h:(r,y)∈Ω:=(init (t,y)).1
    obtain ⟨c,cp,dc⟩:=ur y r h
    have df:HasDerivAt f (deriv f t) t:=(contMDiff_iff_contDiff.mp ks).differentiable (by decide) t |>.hasDerivAt
    have uf:∃a>0,HasDerivAt f a t:=by
      have invr:(fun z:ℝ=>U (z,y))∘f=id:=funext (fun z=>(init (z,y)).2)
      have w:=dc.comp t df
      rw [invr] at w
      have mul:c*deriv f t=1:=w.unique (hasDerivAt_id t)
      refine ⟨deriv f t,?_,df⟩
      by_contra! hn
      have hz:=mul_nonpos_of_nonneg_of_nonpos cp.le hn
      linarith
    obtain ⟨a,ap,der⟩:=uf
    let arc:=fun z:ℝ=>H.originalCenteredAffinePhase (L y) z
    have j:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L y)).2.2.2.2 r (affine _ h)
    let base:ℝ→M:=Prod.fst∘arc
    have hvel:velocity base r=(arc r).2:=j.physical_jet.2
    have d:=mfderiv_comp_apply t j.physical_jet.1 (mdifferentiableAt_iff_differentiableAt.mpr der.differentiableAt) (1:ℝ)
    change mfderiv RModel STModel (base∘f) t (1:ℝ)=mfderiv RModel STModel base r (mfderiv RModel RModel f t (1:ℝ)) at d
    have rd:mfderiv RModel RModel f t (1:ℝ)=a:=by
      rw [mfderiv_eq_fderiv];change deriv f t=a;exact der.deriv
    rw [rd] at d
    have sc:mfderiv RModel STModel base r a=a • velocity base r:=by
      change mfderiv RModel STModel base r a=a • mfderiv RModel STModel base r (1:ℝ)
      let N:ℝ→L[ℝ]SpaceTimeModel:=mfderiv RModel STModel base r
      change N a=a • N (1:ℝ)
      rw [←N.map_smul];simp
    exact ⟨a,ap,der,d.trans (sc.trans (congrArg (fun u:SpaceTimeModel=>a • u) hvel))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_smooth_inverse_material_clock_gives_an_entire_immersed_time_parametrization_with_its_original_light_speed_metric_and_stationary_action
