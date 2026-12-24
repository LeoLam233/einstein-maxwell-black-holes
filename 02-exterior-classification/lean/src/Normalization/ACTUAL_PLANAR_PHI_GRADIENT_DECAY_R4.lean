import TOD2_NORM_NATIVE_MAXWELL_SPATIAL_HOMOGENEITY_R2
import TOD2_NORM_ACTUAL_PHYSICAL_TRANSVERSE_COORDS_R3
import TOD2_NORM_ACTUAL_NULL_OR_TIMELIKE_ORIGINAL_R3
import TOD2_NORM_ACTUAL_NULL_COLLAR_POTENTIAL_C2
import TOD2_NORM_TRUE_HEIGHT_PHYSICAL_RADIUS_PRICES_R3

/-! Feed the actual Maxwell decay through the one actual
transverse section and its true tangent. This gives the
pointwise native gradient weight of the same complex Φ. -/
namespace EMClassification
open Set Filter Function Tod4 RadialLiftIVP
open scoped Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4640
set_option maxHeartbeats 3400000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_true_plane_Phi_axis_falloff
    (H : ClassificationInput (M:=M) (S:=S)) (δ K : ℝ) (d0 : 0<δ)
    (dH : δ≤H.selectedEnd.exponent) (k0 : 0≤K) :
    ∃B>0,∃C>0,∀(Q:E→L[ℝ]E),(∀x:E,‖Q x‖=‖x‖)→
      ∀Z:ℝ,B≤Z→∀(v:X→ℝ),ContDiff ℝ 2 v→
      (∀x,|v x|≤normTransverseRadius Z x/4)→
      (∀x:X,∀u∈({(1,0),(0,1)}:Set X),|fderiv ℝ v x u|≤K)→
      ∀Φ:X→ℂ,
      let P := fun x=>normOriginalNullCollarChartC2 Q Z v (0,x)
      (∀x u,fderiv ℝ Φ x u=
        (H.normRealTailElectricContraction (P x) (fderiv ℝ P x u):ℂ)+
        Complex.I*(H.normRealTailMagneticContraction (P x) (fderiv ℝ P x u):ℂ))→
      ∀x:X,∀u∈({(1,0),(0,1)}:Set X),
        ‖fderiv ℝ Φ x u‖≤C*(normTransverseRadius Z x)^(-1-δ/2:ℝ) := by
  obtain ⟨R,_r,C,c0,W⟩ := H.norm_native_Maxwell_original_cut_any_spatial_vector
  let B := max 2 (2*R+1)
  let J := 2*C*(1+K)*2^(1+δ/2:ℝ)
  have pJ : 0<J := by positivity
  refine ⟨B,(by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _),J,pJ,?_⟩
  intro Q Qi Z hZ v vC vheight vD Φ P ΦD x u unit
  have z0 : 0<Z := (by norm_num : (0:ℝ)<2).trans_le ((le_max_left (2:ℝ) (2*R+1)).trans hZ)
  let S := normTransverseRadius Z x
  let p := normPhysicalTransverseCollarPoint Z v (0,x)
  have pC : (0,x)∈normOriginalTransverseUnitCollar (1/4) := by
    change (0:ℝ)∈Ioo (-(1/4)) (1/4)
    norm_num
  have q := norm_physical_normalized_collar_stays_far Z z0 v (0,x) vheight pC
  have S0 : 0<S := norm_transverse_radius_positive Z z0 x
  have Sfar : R<‖Q p‖ := by
    rw [Qi]
    have h := (le_max_right (2:ℝ) (2*R+1)).trans hZ
    exact (show R<Z/2 by linarith only [h]).trans_le q.1
  have p1 : 1≤‖p‖ := by
    have h := (le_max_left (2:ℝ) (2*R+1)).trans hZ
    exact (show (1:ℝ)≤Z/2 by linarith only [h]).trans q.1
  let i₀ : X→L[ℝ]NormTransverseCylinder := ContinuousLinearMap.inr ℝ ℝ X
  let U := normPhysicalUnscaledTransverseCollar Z v
  let b := fun x=>U (i₀ x)
  let w := normOriginalPlanarPhysicalPoint u (fderiv ℝ v x u)
  have eqP : P=fun x=>normOriginalTailFrame (0,Q (b x)) := by
    funext x
    have eq := norm_actual_physical_unscaled_same_collar Z z0 v (0,x)
    have id : normNormalizedFromPhysicalTransverse Z (0,x)=(0,x) := by
      unfold normNormalizedFromPhysicalTransverse
      simp
    rw [id] at eq
    change normOriginalTailFrame (0,Q (normPhysicalTransverseCollarPoint Z v (0,x)))=
      normOriginalTailFrame (0,Q (U (i₀ x)))
    rw [eq]
    rfl
  have dU := (norm_actual_physical_collar_map_is_C2 Z v (0,x) vC.contDiffAt).differentiableAt (by decide)
  have db := dU.hasFDerivAt.comp x i₀.hasFDerivAt
  have dv := norm_actual_physical_w_and_horizontal_axes Z v (0,x) (vC.differentiable (by decide) x) u 0
  have bD : fderiv ℝ b x u=w := by
    have D : fderiv ℝ b x=(fderiv ℝ U (0,x)).comp i₀ := db.fderiv
    calc
      fderiv ℝ b x u=fderiv ℝ U (0,x) (0,u) :=
        congrArg (fun T:X→L[ℝ]E=>T u) D
      _=w := dv.trans (by simp only [w,add_zero])
  have line : fderiv ℝ P x u=normOriginalTailFrame (0,Q w) := by
    let L := normOriginalTailFrame.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ ℝ E).comp Q)
    have h : P=L ∘ b := eqP
    have D : fderiv ℝ P x=L.comp (fderiv ℝ b x) :=
      h.symm ▸ (L.hasFDerivAt.comp x db.differentiableAt.hasFDerivAt).fderiv
    calc
      fderiv ℝ P x u=L (fderiv ℝ b x u) := congrArg (fun T:X→L[ℝ]V4=>T u) D
      _=normOriginalTailFrame (0,Q w) := by rw [bD];rfl
  have uW : ‖w‖≤1+K := by
    have E₁ := norm_original_cartesian_axis_has_unit_norm 0
    have E₂ := norm_original_cartesian_axis_has_unit_norm 1
    have E₃ := norm_original_cartesian_axis_has_unit_norm 2
    have d := vD x u unit
    have H := norm_add_le (u.1 • endUnitAxis (0:Ix3)+u.2 • endUnitAxis (1:Ix3))
      (fderiv ℝ v x u • endUnitAxis (2:Ix3))
    have H₂ := norm_add_le (u.1 • endUnitAxis (0:Ix3)) (u.2 • endUnitAxis (1:Ix3))
    simp only [norm_smul,E₁,E₂,E₃,mul_one,Real.norm_eq_abs] at H H₂
    change ‖u.1 • endUnitAxis (0:Ix3)+u.2 • endUnitAxis (1:Ix3)+fderiv ℝ v x u • endUnitAxis (2:Ix3)‖≤_
    have one : |u.1|+|u.2|=1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at unit
      rcases unit with rfl|rfl <;> norm_num
    linarith only [H,H₂,d,one]
  rw [ΦD,line]
  have A := W (Q p) Sfar (Q w)
  change |H.normRealTailElectricContraction (P x) (normOriginalTailFrame (0,Q w))|≤_ ∧
    |H.normRealTailMagneticContraction (P x) (normOriginalTailFrame (0,Q w))|≤_ at A
  rw [Qi,Qi] at A
  have fall : ‖p‖^(-1-H.selectedEnd.exponent/2:ℝ)≤
      2^(1+δ/2:ℝ)*S^(-1-δ/2:ℝ) := by
    have q := norm_physical_height_power_transfer S ‖p‖ (1+δ/2) S0 q.2.1
      (by linarith only [d0])
    rw [show -(1+δ/2)= -1-δ/2 by ring] at q
    exact (Real.rpow_le_rpow_of_exponent_le p1 (by linarith only [dH])).trans q
  have r : C*‖p‖^(-1-H.selectedEnd.exponent/2:ℝ)*‖w‖≤C*
      (2^(1+δ/2:ℝ)*S^(-1-δ/2:ℝ))*(1+K) :=
    mul_le_mul (mul_le_mul_of_nonneg_left fall c0.le) uW (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (A.1.trans r) (A.2.trans r)).trans_eq (by unfold J S;ring)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_true_plane_Phi_axis_falloff
