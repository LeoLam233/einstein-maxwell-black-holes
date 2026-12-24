import C30RSeatEndsTheTwoGenuineNormalColumnsOfTheOnePhysicalDoubleExponentialAndTheTrueAngularDerivativeAreItsEntireIntrinsicFirstJetAtEachAngularOriginR2
import TOD6_OTHER_END_ACTUAL_C30R_TWO_INDEPENDENT_MOVING_NORMAL_CHARTS_OF_THE_REAL_EXTERIOR_TRANSPORT_THE_ORIGINAL_METRIC_MAXWELL_FIELD_KILLING_COVECTOR_AND_STATIONARY_SOURCES_BY_THE_FULL_ANGULAR_JACOBIAN_WITHOUT_A_LABEL_PERIOD
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- On the actual signed writer and the same angular manifold, differentiating
the material return identifies both original tensors in every normal and
angular slot. Neither exterior membership of the signed collar nor an
auxiliary continuation of the metric or Maxwell field is used. -/
theorem the_true_signed_boost_return_of_a_material_writer_implies_the_pointwise_weighted_identity_for_its_own_pulled_back_original_metric_and_faraday_in_every_tangent_pair
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (H:ClassificationInput (M:=M) (S:=S))(J:(ℝ×ℝ)×C→M)(m:C)(a T:ℝ):
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=I.prod I
 let step:=fun z:(ℝ×ℝ)×C=>((a*z.1.1,a⁻¹*z.1.2),z.2)
 let ds:=fun v:(ℝ×ℝ)×(ℝ×ℝ)=>((a*v.1.1,a⁻¹*v.1.2),v.2)
 let pull:=fun (g:(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ) (z:(ℝ×ℝ)×C) (u v:(ℝ×ℝ)×(ℝ×ℝ))=>
   g (J z) (mfderiv L STModel J z u) (mfderiv L STModel J z v)
 (∀ᶠ z in 𝓝 ((0:ℝ×ℝ),m),ContMDiffAt L STModel ∞ J z)→
 (∀ᶠ z in 𝓝 ((0:ℝ×ℝ),m),H.flow.eval T (J z)=J (step z))→
 ∀ᶠ z in 𝓝 ((0:ℝ×ℝ),m),∀u v:(ℝ×ℝ)×(ℝ×ℝ),
    (pull H.g z u v=pull H.g (step z) (ds u) (ds v) ∧
     pull H.F z u v=pull H.F (step z) (ds u) (ds v)) ∧
    ∀α β:ℝ,ds u=α • u→ds v=β • v→
     pull H.g z u v=α*β*pull H.g (step z) u v ∧
     pull H.F z u v=α*β*pull H.F (step z) u v:=by
 intro I L step ds pull smooth hit
 let N:(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=(a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
 have norm:∀u:ℝ×ℝ,N u=(a*u.1,a⁻¹*u.2):=fun _=>rfl
 have sc:Continuous step:=(N.continuous.comp continuous_fst).prodMk continuous_snd
 have at0:step ((0:ℝ×ℝ),m)=((0:ℝ×ℝ),m):=by simp [step]
 have near:Tendsto step (𝓝 ((0:ℝ×ℝ),m)) (𝓝 ((0:ℝ×ℝ),m)):=by simpa only [at0] using (sc.continuousAt (x:=((0:ℝ×ℝ),m))).tendsto
 have gd(z:(ℝ×ℝ)×C):MDifferentiableAt L I ((N:(ℝ×ℝ)→ℝ×ℝ)∘Prod.fst) z:=
   (mdifferentiableAt_iff_differentiableAt.mpr N.differentiableAt).comp z mdifferentiableAt_fst
 have sd(z:(ℝ×ℝ)×C):MDifferentiableAt L L step z:=(gd z).prodMk mdifferentiableAt_snd
 have der(z:(ℝ×ℝ)×C)(v:(ℝ×ℝ)×(ℝ×ℝ)):(show (ℝ×ℝ)×(ℝ×ℝ) from mfderiv L L step z v)=ds v:=by
   change (mfderiv L L (fun t:(ℝ×ℝ)×C=>(((N:(ℝ×ℝ)→ℝ×ℝ)∘Prod.fst) t,Prod.snd t)) z) v=_
   rw [mfderiv_prodMk (gd z) mdifferentiableAt_snd,
      mfderiv_comp z (mdifferentiableAt_iff_differentiableAt.mpr N.differentiableAt) mdifferentiableAt_fst,mfderiv_fst,mfderiv_snd,mfderiv_eq_fderiv,N.fderiv]
   rfl
 filter_upwards [smooth,near.eventually smooth,eventually_eventually_nhds.mpr hit] with z sz tz ez
 let Φ:=H.flow.eval T
 let V:((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ]SpaceTimeModel:=mfderiv L STModel J z
 let W:((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ]SpaceTimeModel:=mfderiv L STModel J (step z)
 have same:(Φ∘J)=ᶠ[𝓝 z](J∘step):=ez
 have ch:=same.mfderiv_eq (I:=L) (I':=STModel)
 rw [mfderiv_comp z ((H.metric_stationary T).1.contMDiffAt.mdifferentiableAt (by simp)) (sz.mdifferentiableAt (by simp)),
     mfderiv_comp z (tz.mdifferentiableAt (by simp)) (sd z)] at ch
 have hit0:Φ (J z)=J (step z):=same.self_of_nhds
 have dv(v:(ℝ×ℝ)×(ℝ×ℝ)):H.framePush T (J z) (V v)=W (ds v):=by
   have h:=congrArg (fun D:((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ]SpaceTimeModel=>D v) ch
   exact h.trans (congrArg W (der z v))
 have eq(u v:(ℝ×ℝ)×(ℝ×ℝ)):
    pull H.g z u v=pull H.g (step z) (ds u) (ds v) ∧
    pull H.F z u v=pull H.F (step z) (ds u) (ds v):=by
   change H.g (J z) (V u) (V v)=H.g (J (step z)) (W (ds u)) (W (ds v)) ∧
     H.F (J z) (V u) (V v)=H.F (J (step z)) (W (ds u)) (W (ds v))
   rw [←dv u,←dv v,←hit0]
   exact ⟨(H.metric_stationary T).2 _ _ _,(H.field_stationary T).2 _ _ _⟩
 intro u v
 refine ⟨eq u v,?_⟩
 intro α β eu ev
 have scl(g:(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ):pull g (step z) (α • u) (β • v)=α*β*pull g (step z) u v:=by
   let G:ChartBilinear:=g (J (step z))
   change G (W (α • u)) (W (β • v))=α*β*G (W u) (W v)
   rw [map_smul,map_smul]
   simp only [map_smul,smul_apply,smul_eq_mul];ring
 obtain ⟨a0,b0⟩:=eq u v
 rw [eu,ev] at a0 b0
 exact ⟨a0.trans (scl H.g),b0.trans (scl H.F)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_signed_boost_return_of_a_material_writer_implies_the_pointwise_weighted_identity_for_its_own_pulled_back_original_metric_and_faraday_in_every_tangent_pair
