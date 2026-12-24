import TOD2_NORM_TRUE_RADIAL_ENDPOINT_COHERENCE
import TOD2_NORM_TRUE_HEIGHT_PHYSICAL_RADIUS_PRICES_R3
import TOD2_NORM_SELECT_TRUE_GLOBAL_HEIGHT_PATHS_R4
import TOD2_NORM_RADIAL_GRAPH_COHERENCE_R2

/-! Construct actual radial height histories on the entire
plane. The Picard stage works with the smooth saturation;
the proved prefix bound removes that saturation everywhere
on the returned history, so its ODE is the original one. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4480
set_option maxHeartbeats 2750000
local notation "E" => SpaceModel
local notation "X" => NormPlane

def normPhysicalQInPlanarCoordinates (q : E→Fin 2→ℝ) (x : X) (z : ℝ) : X :=
  (q (normOriginalPlanarPhysicalPoint x z) 0,q (normOriginalPlanarPhysicalPoint x z) 1)

theorem norm_actual_true_height_histories_all_radii
    (q : E→Fin 2→ℝ) (Z A C δ : ℝ) (hZ : 0<Z) (large : A<Z/2)
    (C0 : 0≤C) (δ0 : 0<δ) (δ1 : δ<1)
    (hq : ∀p:E,A<‖p‖→∀i:Fin 2,NormWeightedCartesianJet (fun w=>q w i) 0 p
      (C*‖p‖^(-δ:ℝ)) (C*‖p‖^(-1-δ:ℝ)) (C*‖p‖^(-2-δ:ℝ)))
    (small : let K := C*(2^δ+2^(1+δ)); 2*K*(1+1/δ)*Z^(-δ:ℝ)≤1/2)
    (amplitude : let K := C*(2^δ+2^(1+δ)); ((2*K)/(1-δ))*Z^(-δ:ℝ)≤1/4) :
    ∃Y:X→ℝ→ℝ,ContDiff ℝ (1+1) (fun x=>Y x 1) ∧
      (∀x,TrueRadialHeightPath (normPhysicalQInPlanarCoordinates q) Z x (Y x)) ∧
      (∀x,∀t∈Icc (0:ℝ) 1,|Y x t|≤normTransverseRadius Z (t • x)/4) ∧
      ∀x,HasDerivAt (fun s:ℝ=>Y (s • x) 1)
        (polarHeightField (normPhysicalQInPlanarCoordinates q) Z x 1 (Y x 1)) 1 := by
  let K := C*(2^δ+2^(1+δ))
  let F := normOriginalSaturatedHeightActual q Z
  let r := fun x:X=>fun t:ℝ=>normTransverseRadius Z (t • x)
  let ρ := normOriginalPlanarRadius
  have K0 : 0≤K := mul_nonneg C0 (add_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by norm_num) _))
  have r0 (x:X) (t:ℝ) : 0<r x t := norm_transverse_radius_positive Z hZ _
  have cr (x:X) : Continuous (r x) := by
    have gr : Continuous (normTransverseRadius Z) := by unfold normTransverseRadius;fun_prop
    exact gr.comp (continuous_id.smul continuous_const)
  have crp (x:X) (e:ℝ) : Continuous (fun t=> (r x t)^e) :=
    continuous_iff_continuousAt.mpr (fun t=>(cr x).continuousAt.rpow_const (Or.inl (r0 x t).ne'))
  let L : X→HeightPath := fun x=>⟨fun t=>(2*ρ x*K)*(r x t.val)^(-1-δ:ℝ),
    (continuous_const.mul (crp x (-1-δ))).comp continuous_subtype_val⟩
  let M : X→HeightPath := fun x=>⟨fun t=>(2*ρ x*K)*(r x t.val)^(-δ:ℝ),
    (continuous_const.mul (crp x (-δ))).comp continuous_subtype_val⟩
  have L0 (x:X) (t:Time) : 0≤L x t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) K0)
      (Real.rpow_nonneg (r0 x t.val).le _)
  have Lint (x:X) : (∫s in (0:ℝ)..1,L x (ParallelIVP.clamp s))≤1/2 := by
    have f : (∫s in (0:ℝ)..1,L x (ParallelIVP.clamp s))=
        ∫s in (0:ℝ)..1,(2*K)*(ρ x*(r x s)^(-1-δ:ℝ)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro s hs
      simp only [L,ParallelIVP.clamp_eq (⟨s,hs⟩:Time),ContinuousMap.coe_mk]
      ring
    rw [f,intervalIntegral.integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left (norm_height_true_vertical_radial_price Z δ hZ δ0 x)
      (mul_nonneg (by norm_num) K0)).trans_eq (by ring)).trans small
  obtain ⟨smooth,srcA,srcL⟩ := norm_actual_saturated_height_real_q_input q Z A C δ hZ large C0 δ0 hq
  have diff (x:X) (t:Time) (y y':ℝ) :
      ‖F (t.val,(x,y))-F (t.val,(x,y'))‖≤L x t*‖y-y'‖ :=
    ((srcL t.val x).2 y y').trans_eq (by dsimp only [L,r,ContinuousMap.coe_mk];ring)
  have vert (x:X) (t:Time) (y:ℝ) :
      ‖fderiv ℝ F (t.val,(x,y)) (0,(0,1))‖≤L x t :=
    ((srcL t.val x).1 y).trans_eq (by dsimp only [L,r,ContinuousMap.coe_mk];ring)
  have amp (x:X) (t:Time) (y:ℝ) : ‖F (t.val,(x,y))‖≤M x t := srcA t.val x y
  obtain ⟨Y,Yreg,Yh⟩ := norm_select_global_height_family F smooth L M L0 Lint diff vert amp
  have tube (x:X) (t:Time) : |Y x t.val|≤r x t.val/4 ∧
      normSmoothScaledHeight (r x t.val) (Y x t.val)=Y x t.val := by
    have hi : (∫s in (0:ℝ)..t.val,M x (ParallelIVP.clamp s))=
        ∫s in (0:ℝ)..t.val,(2*K)*(ρ x*(r x s)^(-δ:ℝ)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le t.2.1]
      intro s hs
      have h : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.2.2⟩
      simp only [M,ParallelIVP.clamp_eq (⟨s,h⟩:Time),ContinuousMap.coe_mk]
      ring
    have addr := ((Yh x).2 t).2
    rw [hi,intervalIntegral.integral_const_mul,Real.norm_eq_abs] at addr
    exact norm_true_height_prefix_reenters_real_strip Z δ (2*K) t.val hZ δ0 δ1 t.2.1
      (mul_nonneg (by norm_num) K0) amplitude x (Y x) addr
  have truePhase (x:X) (t:Time) :
      F (t.val,(x,Y x t.val))=
        polarHeightField (normPhysicalQInPlanarCoordinates q) Z x t.val (Y x t.val) := by
    unfold F normOriginalSaturatedHeightActual normOriginalHeightPhasePoint
    dsimp only
    rw [(tube x t).2]
    rfl
  refine ⟨Y,Yreg,fun x=>⟨(Yh x).1,?_⟩,fun x t ht=>(tube x ⟨t,ht⟩).1,?_⟩
  · intro t ht
    exact (truePhase x ⟨t,ht⟩) ▸ ((Yh x).2 ⟨t,ht⟩).1
  · have clipPath (x:X) : TrueRadialHeightPath (normClippedPhysicalPlanarQ q Z) Z x (Y x) := by
      refine ⟨(Yh x).1,fun t ht=>?_⟩
      rw [norm_clipped_true_radial_phase_exact]
      exact ((Yh x).2 ⟨t,ht⟩).1
    intro x
    have e := norm_original_true_radial_path_unique_from_actual_phase F smooth.continuous
      (normClippedPhysicalPlanarQ q Z) Z (norm_clipped_true_radial_phase_exact q Z)
      L L0 Lint diff Y clipPath x
    exact (truePhase x ⟨1,by norm_num⟩) ▸ e

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_actual_true_height_histories_all_radii

