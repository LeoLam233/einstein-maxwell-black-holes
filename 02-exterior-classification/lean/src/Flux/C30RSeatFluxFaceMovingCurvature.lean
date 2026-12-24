import _native_ldh_flux_15.C30RSeatFluxFaceMovingGram
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

def faceSourceShift (r:ChartBilinear)(j:V→L[ℝ]E)(t:E)(k:ℝ):V:=
  actualNativeFiniteFaceRaisedHeight r j (k • (r t).comp j)

def faceSourceCurvature (r:ChartBilinear)(j:V→L[ℝ]E)(t:E)(k:ℝ)(L:E→L[ℝ]E)(c:Ix4→ℝ)
    (fields:Ix4→ChartBilinear):V→L[ℝ]ℝ:=
  let X:=faceSourceShift r j t k
  ∑ i:Ix4,c i • (((fields i).flip (L (j X))).comp (L.comp j))

theorem original_moving_projective_curvature_conormal_is_continuous_in_the_genuine_four_ambient_forms_and_section_jet
    {I:Type*}{f:Filter I}{r:I→ChartBilinear}{r₀:ChartBilinear}
    {j:I→V→L[ℝ]E}{j₀:V→L[ℝ]E}{t:I→E}{t₀:E}{k:I→ℝ}{k₀:ℝ}
    {L:I→E→L[ℝ]E}{L₀:E→L[ℝ]E}{c:I→Ix4→ℝ}{c₀:Ix4→ℝ}{fields:I→Ix4→ChartBilinear}{fields₀:Ix4→ChartBilinear}
    (rl:Tendsto r f (𝓝 r₀))(jl:Tendsto j f (𝓝 j₀))(tl:Tendsto t f (𝓝 t₀))(kl:Tendsto k f (𝓝 k₀))
    (dl:Tendsto L f (𝓝 L₀))(cl:∀i,Tendsto (fun x=>c x i) f (𝓝 (c₀ i)))
    (fl:∀i,Tendsto (fun x=>fields x i) f (𝓝 (fields₀ i)))
    (sy:∀v w,r₀ v w=r₀ w v)(pd:∀u:V,u≠0→0<r₀ (j₀ u) (j₀ u)):
    let X:=fun x=>faceSourceShift (r x) (j x) (t x) (k x)
    let X₀:=faceSourceShift r₀ j₀ t₀ k₀
    let Ω:=fun x=>faceSourceCurvature (r x) (j x) (t x) (k x) (L x) (c x) (fields x)
    let Ω₀:=faceSourceCurvature r₀ j₀ t₀ k₀ L₀ c₀ fields₀
    Tendsto X f (𝓝 X₀) ∧ (∀i,Tendsto (fun x=>Ω x (endUnitAxis i)) f (𝓝 (Ω₀ (endUnitAxis i)))) ∧
      Tendsto (fun x=>actualNativeFiniteFaceRaisedHeight (r x) (j x) (Ω x)) f (𝓝 (actualNativeFiniteFaceRaisedHeight r₀ j₀ Ω₀)):=by
  intro X X₀ Ω Ω₀
  have bar(i:Ix3):Tendsto (fun x=>j x (endUnitAxis i)) f (𝓝 (j₀ (endUnitAxis i))):=moving_apply jl tendsto_const_nhds
  have a(i:Ix3):Tendsto (fun x=>(k x • ((r x) (t x)).comp (j x)) (endUnitAxis i)) f
      (𝓝 ((k₀ • (r₀ t₀).comp j₀) (endUnitAxis i))):=by
    change Tendsto (fun x=>k x * (r x) (t x) (j x (endUnitAxis i))) f (𝓝 (k₀*r₀ t₀ (j₀ (endUnitAxis i))))
    exact kl.mul (moving_apply (moving_apply rl tl) (bar i))
  have xl:Tendsto X f (𝓝 X₀):=actual_raised_face_vector_converges_from_the_unraised_physical_data rl jl a sy pd
  have running:=moving_apply dl (moving_apply jl xl)
  have comp(i:Ix3):Tendsto (fun x=>Ω x (endUnitAxis i)) f (𝓝 (Ω₀ (endUnitAxis i))):=by
    have cost(m:Ix4):Tendsto
        (fun x=>c x m*(fields x m (L x (j x (endUnitAxis i))) (L x (j x (X x))))) f
        (𝓝 (c₀ m*(fields₀ m (L₀ (j₀ (endUnitAxis i))) (L₀ (j₀ X₀))))):=
      (cl m).mul (moving_apply (moving_apply (fl m) (moving_apply dl (bar i))) running)
    simpa only [Ω,Ω₀,faceSourceCurvature,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,smul_eq_mul] using (tendsto_finsetSum Finset.univ (fun m _=>cost m))
  exact ⟨xl,comp,actual_raised_face_vector_converges_from_the_unraised_physical_data rl jl comp sy pd⟩

#print axioms original_moving_projective_curvature_conormal_is_continuous_in_the_genuine_four_ambient_forms_and_section_jet
end
end EMClassification.Tod3.C30RSeatFlux
