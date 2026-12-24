import C30RSeatEndsAffineLift
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Basic
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section

/-- On the true invariant open ordinary band the angular orbit can move between
many physical charts. A small-time differential law in the actual circulating
affine read propagates by adding times, including at a missing origin. The
proof uses neighborhoods along each original orbit, never compactness of the
whole band or a global chart spanning the finite affine segment. -/
theorem the_same_affine_gain_cocycle_propagates_its_native_local_covariant_differential_at_every_real_stationary_time_and_has_zero_first_jet_at_every_open_pointwise_return
    {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
    [IsManifold 𝓘(ℝ,A) ∞ X](P:ℝ→X→X)(B:ℝ→X→ℝ×ℝ)
    (η:X→A→L[ℝ]ℝ)(pc:Continuous (fun w:ℝ×X=>P w.1 w.2))
    (ps:∀t,MDifferentiable 𝓘(ℝ,A) 𝓘(ℝ,A) (P t))
    (idP:∀x,P 0 x=x)(addP:∀s t x,P (s+t) x=P s (P t x))
    (positive:∀s x,0<(B s x).2)
    (actualLaw:∀s t x,B (s+t) (P s x)=
      (readLift (B s (P s x)) (B t x).1,(B s (P s x)).2*(B t x).2)):
    let I:=𝓘(ℝ,A)
    let F:=fun (s:ℝ)(x:X)=>Real.log ((B s (P s x)).2)⁻¹
    let law:=fun (s:ℝ)(x:X)=>HasMFDerivAt I RModel (F s) x
       (η x-(η (P s x)).comp (show A→L[ℝ]A from mfderiv I I (P s) x))
    (∀x:X,∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),x),law w.1 w.2)→
      (∀s x,law s x) ∧
      ∀T:ℝ,∀W:Set X,IsOpen W→(∀x∈W,P T x=x)→∀x∈W,HasMFDerivAt I RModel (F T) x 0:=by
  intro I F law seed
  have addF(s t:ℝ):F (s+t)=(F t)+(F s∘P t):=by
    funext x
    change Real.log ((B (s+t) (P (s+t) x)).2)⁻¹=F t x+F s (P t x)
    rw [addP,actualLaw]
    change Real.log (((B s (P s (P t x))).2*(B t (P t x)).2)⁻¹)=
      Real.log ((B t (P t x)).2)⁻¹+Real.log ((B s (P s (P t x))).2)⁻¹
    rw [mul_inv_rev,Real.log_mul (inv_ne_zero (positive t (P t x)).ne') (inv_ne_zero (positive s (P s (P t x))).ne')]
  have step(s t:ℝ)(x:X)(small:law s (P t x))(old:law t x):law (s+t) x:=by
    let X₁:=P t x;let L:A→L[ℝ]A:=mfderiv I I (P t) x; let J:A→L[ℝ]A:=mfderiv I I (P s) X₁
    have cmp:P (s+t)=P s∘P t:=funext (addP s t)
    have rate:mfderiv I I (P (s+t)) x=J.comp L:=by
      rw [cmp];exact mfderiv_comp x (ps s X₁) (ps t x)
    have along:=small.comp x (ps t x).hasMFDerivAt
    have joined:=old.add along
    change HasMFDerivAt I RModel (F (s+t)) x _
    rw [addF,rate,addP]
    have ar : η x-(η (P s X₁)).comp (J.comp L)=
        (η x-(η X₁).comp L)+((η X₁-(η (P s X₁)).comp J).comp L) := by
      apply ContinuousLinearMap.ext
      intro v
      change η x v-η (P s X₁) (J (L v))=
        (η x v-η X₁ (L v))+(η X₁ (L v)-η (P s X₁) (J (L v)))
      abel
    rw [ar]
    exact joined
  have entire(x:X):∀s,law s x:=by
    let times:Set ℝ:={t|law t x}
    have around(s:ℝ):∀ᶠ t:ℝ in 𝓝 s,t∈times↔s∈times:=by
      have fw:Continuous (fun t:ℝ=>(t-s,P s x)):=(continuous_id.sub continuous_const).prodMk continuous_const
      have bw:Continuous (fun t:ℝ=>(s-t,P t x)):=(continuous_const.sub continuous_id).prodMk (pc.comp (continuous_id.prodMk continuous_const))
      have f:Tendsto (fun t:ℝ=>(t-s,P s x)) (𝓝 s) (𝓝 ((0:ℝ),P s x)):=by simpa only [sub_self] using fw.tendsto s
      have b:Tendsto (fun t:ℝ=>(s-t,P t x)) (𝓝 s) (𝓝 ((0:ℝ),P s x)):=by simpa only [sub_self] using bw.tendsto s
      filter_upwards [f.eventually (seed (P s x)),b.eventually (seed (P s x))] with t plus minus
      exact ⟨fun yes=>sub_add_cancel s t ▸ step (s-t) t x minus yes,fun yes=>sub_add_cancel t s ▸ step (t-s) s x plus yes⟩
    have op:IsOpen times:=isOpen_iff_mem_nhds.mpr fun s hs=>(around s).mono (fun _ e=>e.mpr hs)
    have neg:IsOpen timesᶜ:=isOpen_iff_mem_nhds.mpr fun s hs=>(around s).mono (fun _ e h=>hs (e.mp h))
    have all:times=univ:=(show IsClopen times from ⟨isOpen_compl_iff.mp neg,op⟩).eq_univ ⟨0,(seed x).self_of_nhds⟩
    intro s;change s∈times;rw [all];exact mem_univ s
  refine ⟨fun s x=>entire x s,?_⟩
  intro T W wo fix x hx
  have germ:P T=ᶠ[𝓝 x]id:=Filter.mem_of_superset (wo.mem_nhds hx) (fun y hy=>fix y hy)
  have Ji:mfderiv I I (P T) x=ContinuousLinearMap.id ℝ A:=by
    have eq : P T x = x := fix x hx
    have v := germ.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_id] at v
    exact v.trans (by apply ContinuousLinearMap.ext; intro w; rfl)
  have root:=entire x T
  change HasMFDerivAt I RModel (F T) x (η x-(η (P T x)).comp (show A→L[ℝ]A from mfderiv I I (P T) x)) at root
  rwa [fix x hx,Ji,ContinuousLinearMap.comp_id,sub_self] at root
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_affine_gain_cocycle_propagates_its_native_local_covariant_differential_at_every_real_stationary_time_and_has_zero_first_jet_at_every_open_pointwise_return
