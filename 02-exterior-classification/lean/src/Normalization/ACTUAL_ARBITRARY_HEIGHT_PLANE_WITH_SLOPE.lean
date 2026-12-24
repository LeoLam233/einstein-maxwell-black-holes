import TOD2_NORM_ACTUAL_TRUE_HEIGHT_WITH_SLOPE_R5
import TOD2_NORM_ACTUAL_RADIAL_GRAPH_ANNIHILATION
import TOD2_NORM_ACTUAL_WHOLE_PLANE_GREEN_SOURCE_R2
import TOD2_NORM_ACTUAL_NULL_OR_TIMELIKE_ORIGINAL_R3

/-! Fix e and the raw phase before choosing Z. The original q
then produces the actual transverse graph at every sufficiently
large Z, not merely a separate bounded set of heights. -/
namespace EMClassification
open Set Filter Function Matrix Tod4 RadialLiftIVP
open scoped Manifold Topology ContDiff BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4520
set_option maxHeartbeats 3300000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem norm_actual_original_transverse_planes_and_slope_at_every_large_height
    (q : E→Fin 2→ℝ) (A C δ : ℝ) (C0 : 0≤C) (d : 0<δ) (d1 : δ<1)
    (hq : ∀p:E,A<‖p‖→∀i:Fin 2,NormWeightedCartesianJet (fun w=>q w i) 0 p
      (C*‖p‖^(-δ:ℝ)) (C*‖p‖^(-1-δ:ℝ)) (C*‖p‖^(-2-δ:ℝ))) :
    ∃B>0,∀Z:ℝ,B≤Z→∃v:NormPlane→ℝ,ContDiff ℝ 2 v ∧
      (∀x,|v x|≤normTransverseRadius Z x/4) ∧
      (∀x,let a := normActualRadialGraphOffset (normPhysicalQInPlanarCoordinates q) Z v x
         x.1*a.1+x.2*a.2=0) ∧
      ∀x j,|fderiv ℝ v x (normTruePlanarEndpointAxis j)|≤
        (2*(C*((2:ℝ)^δ+2*2^(1+δ:ℝ)))/(1-δ))*(normTransverseRadius Z x)^(-δ:ℝ) := by
  let K := C*(2^δ+2^(1+δ:ℝ))
  have w : Tendsto (fun Z:ℝ=>Z^(-δ:ℝ)) atTop (𝓝 0) := _root_.tendsto_rpow_neg_atTop d
  have wL : Tendsto (fun Z:ℝ=>2*K*(1+1/δ)*Z^(-δ:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using w.const_mul (2*K*(1+1/δ))
  have wA : Tendsto (fun Z:ℝ=>((2*K)/(1-δ))*Z^(-δ:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using w.const_mul ((2*K)/(1-δ))
  obtain ⟨Aₗ,hl⟩ := eventually_atTop.mp (wL.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  obtain ⟨Aₐ,ha⟩ := eventually_atTop.mp (wA.eventually (Iio_mem_nhds (show (0:ℝ)<1/8 by norm_num)))
  let B := max (max 1 (2*A+1)) (max Aₗ Aₐ)
  have B1 : (1:ℝ)≤B := (le_max_left 1 (2*A+1)).trans (le_max_left _ _)
  refine ⟨B,zero_lt_one.trans_le B1,fun Z hZ=>?_⟩
  have PZ : 0<Z := (zero_lt_one.trans_le B1).trans_le hZ
  have small : 2*K*(1+1/δ)*Z^(-δ:ℝ)≤1/2 := (hl Z
    (((le_max_left Aₗ Aₐ).trans (le_max_right _ _)).trans hZ)).le
  have amp : (2*K)/(1-δ)*Z^(-δ:ℝ)≤1/8 := (ha Z
    (((le_max_right Aₗ Aₐ).trans (le_max_right _ _)).trans hZ)).le
  have large : A<Z/2 := by
    have J := (((le_max_right (1:ℝ) (2*A+1)).trans (le_max_left _ _)).trans hZ)
    linarith only [J]
  obtain ⟨Y,reg,_walk,price,rad,slope⟩ :=
    norm_actual_true_height_and_slope_all_radii q Z A C δ PZ large C0 d d1 hq small amp
  let v := fun x=>Y x 1
  exact ⟨v,reg,fun x=>by simpa only [one_smul,v] using price x 1 (by norm_num),
    norm_true_radial_graph_annihilation_of_endpoint (normPhysicalQInPlanarCoordinates q) Z v reg rad,slope⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_original_transverse_planes_and_slope_at_every_large_height
