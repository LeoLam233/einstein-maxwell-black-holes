import _native_ldh_flux_15.C30RSeatFluxFaceMovingCurvature
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

def actualFiniteFaceLapseSquareRead (r:ChartBilinear)(j:V→L[ℝ]E)(T:E)(k:ℝ):ℝ:=
  let X:=faceSourceShift r j T k
  r (j X) (j X)-k^2*r T T

theorem genuine_spacelike_graph_solves_its_actual_mixed_Killing_row_with_no_extra_shift
    (r:ChartBilinear)(j:V→L[ℝ]E)(T:E)(k:ℝ)
    (sy:∀a b,r a b=r b a)(pv:∀v:V,v≠0→0<r (j v) (j v)):
    ∀v:V,r (j (faceSourceShift r j T k)) (j v)=k*r T (j v):=by
  have pos(u:Tangent)(ne:u≠0):0<spinPhysicalQuadratic (actualNativeFiniteFaceGram r (fun i=>j (endUnitAxis i))) u:=by
    let v:V:=WithLp.toLp 2 u
    have vn:v≠0:=fun w=>ne (congrArg (fun a:V=>a.ofLp) w)
    exact (pv v vn).trans_eq (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent r j v)
  exact actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents r j _ sy pos

theorem vanishing_at_the_actual_incident_Killing_plane_annuls_the_true_graph_lapse_square
    (r:ChartBilinear)(j:V→L[ℝ]E)(T:E)(k:ℝ)
    (sy:∀a b,r a b=r b a)(pos:∀v:V,v≠0→0<r (j v) (j v))
    (hit:∀z:E,(∀v:V,r z (j v)=0)→-(r z T)=0):
    actualFiniteFaceLapseSquareRead r j T k=0:=by
  let X:=faceSourceShift r j T k
  have row:=genuine_spacelike_graph_solves_its_actual_mixed_Killing_row_with_no_extra_shift r j T k sy pos
  have perp(v:V):r (k • T-j X) (j v)=0:=by
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
    rw [show r (j X) (j v)=k*r T (j v) from row v,sub_self]
  have a:=hit (k • T-j X) perp
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul] at a
  have b:r (j X) (j X)=k*r T (j X):=row X
  rw [sy T (j X)] at b
  change r (j X) (j X)-k^2*r T T=0
  rw [b,show r (j X) T=k*r T T by linarith only [a]]
  ring

theorem the_same_positive_graph_lapse_is_zero_at_the_face_from_the_original_Killing_Gram_split
    {I:Type*}{f:Filter I}{r:I→ChartBilinear}{r₀:ChartBilinear}{j:I→V→L[ℝ]E}{j₀:V→L[ℝ]E}
    {t:I→E}{t₀:E}{k:I→ℝ}{k₀:ℝ}{N:I→ℝ}
    (rl:Tendsto r f (𝓝 r₀))(jl:Tendsto j f (𝓝 j₀))(tl:Tendsto t f (𝓝 t₀))(kl:Tendsto k f (𝓝 k₀))
    (xl:Tendsto (fun i=>faceSourceShift (r i) (j i) (t i) (k i)) f (𝓝 (faceSourceShift r₀ j₀ t₀ k₀)))
    (sy:∀a b,r₀ a b=r₀ b a)(pd:∀v:V,v≠0→0<r₀ (j₀ v) (j₀ v))
    (hit:∀z:E,(∀v:V,r₀ z (j₀ v)=0)→-(r₀ z t₀)=0)
    (nn:∀ᶠi in f,0≤N i)(slice:∀ᶠi in f,(N i)^2=actualFiniteFaceLapseSquareRead (r i) (j i) (t i) (k i)):
    Tendsto N f (𝓝 0):=by
  have v:=moving_apply jl xl
  have n:Tendsto (fun i=>actualFiniteFaceLapseSquareRead (r i) (j i) (t i) (k i)) f (𝓝 (actualFiniteFaceLapseSquareRead r₀ j₀ t₀ k₀)):=
    (moving_apply (moving_apply rl v) v).sub ((kl.pow 2).mul (moving_apply (moving_apply rl tl) tl))
  rw [vanishing_at_the_actual_incident_Killing_plane_annuls_the_true_graph_lapse_square r₀ j₀ t₀ k₀ sy pd hit] at n
  have sq:Tendsto (fun i=>(N i)^2) f (𝓝 0):=n.congr' (slice.mono fun _ h=>h.symm)
  have raw:=Real.continuous_sqrt.continuousAt.tendsto.comp sq
  rw [Real.sqrt_zero] at raw
  apply raw.congr'
  filter_upwards [nn] with i ni
  exact Real.sqrt_sq ni

#print axioms the_same_positive_graph_lapse_is_zero_at_the_face_from_the_original_Killing_Gram_split
end
end EMClassification.Tod3.C30RSeatFlux
