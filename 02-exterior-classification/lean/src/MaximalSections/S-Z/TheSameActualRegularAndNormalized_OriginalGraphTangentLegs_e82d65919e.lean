import C30RTod5TheMeasuredInteriorAngleOfTheSameActualFiniteGraphSuppliesItsBoundedJetAndStrictPressureInTheTrueRegularSignedRoom

namespace EMClassification.Tod4
open Filter Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- Changing the four physical coordinates on one finite graph does not
lose any spatial tangent leg. The positive constant converting physical
units cancels once we use the actual spatial coordinate of that very
same regular graph. No separately assumed spatial chart inverse is used. -/
theorem c30rTod5_the_same_physical_finite_regraph_maps_onto_all_its_original_regular_tangent_legs
    (h w:V→ℝ)(F:E→E)(q x:V)(I:E≃L[ℝ]E)(s:ℝ)(sp:0<s)
    (hs:DifferentiableAt ℝ h x)(ws:DifferentiableAt ℝ w q):
    let js:=actualGraphTiltedRepackImmersion h
    let jr:=actualGraphTiltedRepackImmersion w
    let f:=fun a:V=>(actualAxisRepack (F (js a))).2
    F (js x)=jr q →
    HasFDerivAt F (s • (I:E→L[ℝ]E)) (js x) →
    (F∘js)=ᶠ[𝓝 x](jr∘f) →
    ∀a:V,∃b:V,I (fderiv ℝ js x b)=fderiv ℝ jr q a:=by
  intro js jr f eq DF same a
  let R:=ContinuousLinearMap.snd ℝ ℝ V ∘L actualAxisRepack.toContinuousLinearMap
  have Jr0(v:V):R (jr v)=v:=by simp [R,jr,actualGraphTiltedRepackImmersion]
  have Js0(v:V):R (js v)=v:=by simp [R,js,actualGraphTiltedRepackImmersion]
  have jsa:DifferentiableAt ℝ js x:=by
    unfold js actualGraphTiltedRepackImmersion
    exact actualAxisRepack.symm.differentiableAt.comp x (hs.prodMk differentiableAt_id)
  have jra:DifferentiableAt ℝ jr q:=by
    unfold jr actualGraphTiltedRepackImmersion
    exact actualAxisRepack.symm.differentiableAt.comp q (ws.prodMk differentiableAt_id)
  have Fjs:=DF.comp x jsa.hasFDerivAt
  have fA:HasFDerivAt f (R.comp ((s • (I:E→L[ℝ]E)).comp (fderiv ℝ js x))) x:=
    R.hasFDerivAt.comp x Fjs
  have f0:f x=q:=by change R (F (js x))=q;rw [eq,Jr0]
  have DFf:HasFDerivAt (jr∘f)
      ((fderiv ℝ jr q).comp (R.comp ((s • (I:E→L[ℝ]E)).comp (fderiv ℝ js x)))) x:=by
    have aJ:HasFDerivAt jr (fderiv ℝ jr q) (f x):=f0.symm ▸ jra.hasFDerivAt
    exact aJ.comp x fA
  have DRead:(s • (I:E→L[ℝ]E)).comp (fderiv ℝ js x)=
      (fderiv ℝ jr q).comp (R.comp ((s • (I:E→L[ℝ]E)).comp (fderiv ℝ js x))):=
    Fjs.unique (DFf.congr_of_eventuallyEq same)
  have JR: R.comp (fderiv ℝ js x)=ContinuousLinearMap.id ℝ V:=by
    apply (R.hasFDerivAt.comp x jsa.hasFDerivAt).unique
    exact (hasFDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v=>Js0 v))
  let L:=R.comp ((s • (I:E→L[ℝ]E)).comp (fderiv ℝ js x))
  have ls:Function.Injective L:=by
    intro u v uv
    have out(z:V):s • I (fderiv ℝ js x z)=fderiv ℝ jr q (L z):=
      congrArg (fun A:V→L[ℝ]E=>A z) DRead
    have Ieq:I (fderiv ℝ js x u)=I (fderiv ℝ js x v):=
      (smul_right_injective E sp.ne') ((out u).trans ((congrArg (fderiv ℝ jr q) uv).trans (out v).symm))
    have eq':fderiv ℝ js x u=fderiv ℝ js x v:=I.injective Ieq
    have JRu:=congrArg (fun K:V→L[ℝ]V=>K u) JR
    have JRv:=congrArg (fun K:V→L[ℝ]V=>K v) JR
    exact JRu.symm.trans ((congrArg R eq').trans JRv)
  obtain ⟨b,hb⟩:∃b:V,L b=s • a:=
    (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp ls (s • a)
  have calcD:s • I (fderiv ℝ js x b)=s • fderiv ℝ jr q a:=by
    change ((s • (I:E→L[ℝ]E)).comp (fderiv ℝ js x)) b=_
    rw [DRead]
    change fderiv ℝ jr q (L b)=_
    rw [hb,map_smul]
  exact ⟨b,smul_right_injective E sp.ne' calcD⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_finite_regraph_maps_onto_all_its_original_regular_tangent_legs
