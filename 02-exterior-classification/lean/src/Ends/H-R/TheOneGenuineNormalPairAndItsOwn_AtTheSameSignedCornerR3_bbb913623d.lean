import C30RSeatEndsTheExactExtremeSharpMetricAtEveryActualAngularMarkHasTheNativeRankOneScreenAndPositiveCommonDilatonOfItsLiteralLimitingErnstTripleR4
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Filter Topology Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "E₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



local notation "V₂" => (ℝ×ℝ)
def actualSharpPhysicalPlaneLift (w:V₂):E:=w.1 • eAxis 2+w.2 • eAxis 3

private theorem normalPartOneScreen (h n g t a b:ℝ):h*(n+g-t*(a*b))=h*(n+(g-t*a*b)):=by ring

def physicalSharpArmAxis (z:E):V₂:=(z 2,z 3)

theorem the_same_actual_nonpositive_corner_generator_in_its_native_normal_frame_gives_exactly_one_deformed_angular_screen_and_one_common_scale_on_the_normal_two_plane
 (g:Cov2)(x v:E)(nv:v 0=0)(mv:v 1=0)
 (geom:∀u w:E,chartB g x u w=(u 0*w 1+u 1*w 0)/2+
   chartB g x (actualSharpPhysicalPlaneLift (physicalSharpArmAxis u)) (actualSharpPhysicalPlaneLift (physicalSharpArmAxis w)))
 (s a b ψ:ℝ):
 let β:=physicalSharpArmAxis
 let screen:=fun u w:V₂=>chartB g x (actualSharpPhysicalPlaneLift u) (actualSharpPhysicalPlaneLift w)
 let B:=originalSharpSpacetimeReadingBook s (g x) v a b ψ
 let l:=(1-s)/(1+s)
 let f:= -screen (β v) (β v)
 let q:=1-l*f
 let u₀:=(1-f+a^2+b^2)/2
 let d:=(u₀+s*(1-u₀))^2+((s-1)*ψ/2)^2
 let L:=(d/q)^(-(2/3):ℝ)*d
 let c:=l*(2-l*f)/q^2
 originalSharpSpacetimeBookStationaryNorm B=f ∧
 ∀i j:Ix4,actualSharpEightValue (originalSharpSpacetimeBookEight i j B)=
 L*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+
    (screen (β (eAxis i)) (β (eAxis j))-c*screen (β v) (β (eAxis i))*screen (β v) (β (eAxis j)))):=by
 intro β screen B l f q u₀ d L c
 have bare:chartB g x v v=screen (β v) (β v):=by simpa only [nv,mv,zero_mul,add_zero,zero_div,zero_add] using geom v v
 have nf:originalSharpSpacetimeBookStationaryNorm B=f:=by
   change originalSharpSpacetimeBookStationaryNorm B= -screen (β v) (β v)
   rw [←bare]
   exact the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity s g x v a b ψ
 have row(k:Ix4):originalSharpSpacetimeBookStationaryRow B k=screen (β v) (β (eAxis k)):=by
   rw [show originalSharpSpacetimeBookStationaryRow B k=chartB g x v (eAxis k) from
      the_true_field_book_stationary_covector_of_any_written_matrix_evaluates_on_its_original_axis s g x v a b ψ k]
   simpa only [nv,mv,zero_mul,add_zero,zero_div,zero_add] using geom v (eAxis k)
 refine ⟨nf,?_⟩
 intro i j
 let p':=originalSharpSpacetimeBookEight i j B
 have ph:actualSharpEightLambda p'=l:=rfl
 have pf:p' 1=f:=nf
 have pq:actualSharpEightQ p'=q:=by
   change 1-actualSharpEightLambda p'*p' 1=1-l*f
   rw [ph,pf]
 have pc:actualSharpEightLambda p'*(2-actualSharpEightLambda p'*p' 1)/(actualSharpEightQ p')^2=c:=by
   change actualSharpEightLambda p'*(2-actualSharpEightLambda p'*p' 1)/(actualSharpEightQ p')^2=l*(2-l*f)/q^2
   rw [ph,pf,pq]
 have pd:actualSharpEightD p'=d:=by
   change ((1-p' 1+a^2+b^2)/2+s*(1-(1-p' 1+a^2+b^2)/2))^2+((s-1)*ψ/2)^2=_
   rw [pf]
 have mark:g x i j=(eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+screen (β (eAxis i)) (β (eAxis j)):=by
   have gg:=geom (eAxis i) (eAxis j)
   simpa only [chartB_axes] using gg
 change (actualSharpEightD p'/actualSharpEightQ p')^(-(2/3):ℝ)*actualSharpEightD p'*
  (g x i j-(actualSharpEightLambda p'*(2-actualSharpEightLambda p'*p' 1)/(actualSharpEightQ p')^2)*
   (originalSharpSpacetimeBookStationaryRow B i*originalSharpSpacetimeBookStationaryRow B j))=_
 rw [pc,pd,pq,mark,row i,row j]
 change L*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+screen (β (eAxis i)) (β (eAxis j))-c*(screen (β v) (β (eAxis i))*screen (β v) (β (eAxis j))))=L*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+(screen (β (eAxis i)) (β (eAxis j))-c*screen (β v) (β (eAxis i))*screen (β v) (β (eAxis j))))
 exact normalPartOneScreen L _ _ c _ _

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_nonpositive_corner_generator_in_its_native_normal_frame_gives_exactly_one_deformed_angular_screen_and_one_common_scale_on_the_normal_two_plane
