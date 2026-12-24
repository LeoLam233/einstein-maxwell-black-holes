import TOD2_NORM_ORIGINAL_TRUE_TRANSVERSE_RADIUS_R2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-! C30R L496–505. Work with the actual Euclidean R of the
lifted physical plane, although the ambient Banach product
uses a max norm. Its inverse weight is integrable for every δ>0. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

theorem norm_transverse_physical_radius_pos (Z : ℝ) (hZ : 0<Z) (p : NormPlane) :
    0<normTransverseRadius Z p := by
  unfold normTransverseRadius
  apply Real.sqrt_pos.2
  have z := sq_pos_of_pos hZ
  nlinarith only [z,sq_nonneg p.1,sq_nonneg p.2]

theorem norm_transverse_physical_radius_continuous (Z : ℝ) :
    Continuous (normTransverseRadius Z) := by
  unfold normTransverseRadius
  fun_prop

theorem norm_transverse_physical_weight_continuous (Z δ : ℝ) (hZ : 0<Z) :
    Continuous (fun p:NormPlane=>normTransverseRadius Z p^(-2-δ:ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (norm_transverse_physical_radius_continuous Z).continuousAt.rpow_const
      (Or.inl (norm_transverse_physical_radius_pos Z hZ p).ne')

theorem norm_transverse_actual_weight_integrable (Z δ : ℝ) (hZ : 1≤Z) (hδ : 0<δ) :
    Integrable (fun p:NormPlane=>normTransverseRadius Z p^(-2-δ:ℝ)) := by
  let r := 1+δ/2
  let B := fun x:ℝ=>(1+‖x‖^2)^(-r/2:ℝ)
  have r1 : (1:ℝ)<r := by dsimp [r];linarith only [hδ]
  have dim : (Module.finrank ℝ ℝ:ℝ)<r := by simpa using r1
  have J : Integrable B (volume : Measure ℝ) :=
    integrable_rpow_neg_one_add_norm_sq (μ:=(volume:Measure ℝ)) dim
  have data : Integrable (fun p:NormPlane=>B p.1*B p.2) := by
    change Integrable (fun p:ℝ×ℝ=>B p.1*B p.2) ((volume:Measure ℝ).prod (volume:Measure ℝ))
    exact J.mul_prod J
  have Z0 : (0:ℝ)<Z := zero_lt_one.trans_le hZ
  refine data.mono' (norm_transverse_physical_weight_continuous Z δ Z0).aestronglyMeasurable
    (Eventually.of_forall (fun p=>?_))
  let S := Z^2+p.1^2+p.2^2
  have s0 : 0<S := by
    dsimp [S]
    nlinarith only [sq_pos_of_pos Z0,sq_nonneg p.1,sq_nonneg p.2]
  have O : 1≤Z^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hZ) (add_nonneg Z0.le zero_le_one)]
  have b₁ : 1+‖p.1‖^2≤S := by
    rw [Real.norm_eq_abs,sq_abs]
    dsimp [S]
    linarith only [O,sq_nonneg p.2]
  have b₂ : 1+‖p.2‖^2≤S := by
    rw [Real.norm_eq_abs,sq_abs]
    dsimp [S]
    linarith only [O,sq_nonneg p.1]
  have E : (-r/2:ℝ)≤0 := by linarith only [r1]
  have U₁ : S^(-r/2:ℝ)≤B p.1 := Real.rpow_le_rpow_of_nonpos (by positivity) b₁ E
  have U₂ : S^(-r/2:ℝ)≤B p.2 := Real.rpow_le_rpow_of_nonpos (by positivity) b₂ E
  change ‖(Real.sqrt S)^(-2-δ:ℝ)‖≤B p.1*B p.2
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    Real.sqrt_eq_rpow,←Real.rpow_mul s0.le]
  calc
    _ = S^(-r/2:ℝ)*S^(-r/2:ℝ) := by
      rw [←Real.rpow_add s0]
      congr 1
      dsimp [r]
      ring
    _ ≤ _ := mul_le_mul U₁ U₂ (Real.rpow_nonneg s0.le _) (by dsimp [B];positivity)

theorem norm_transverse_positive_actual_weighted_lapse
    (Z δ C : ℝ) (hZ : 1≤Z) (hδ : 0<δ) (_C0 : 0≤C)
    (f : NormPlane→ℝ) (cf : Continuous f) (f0 : ∀p,0<f p) (big : ∀p,f p≤C) :
    Integrable (fun p:NormPlane=>f p*normTransverseRadius Z p^(-2-δ:ℝ)) ∧
    0<∫p:NormPlane,f p*normTransverseRadius Z p^(-2-δ:ℝ) := by
  let ψ := fun p:NormPlane=>f p*normTransverseRadius Z p^(-2-δ:ℝ)
  have z : 0<Z := zero_lt_one.trans_le hZ
  have Cψ : Continuous ψ := cf.mul (norm_transverse_physical_weight_continuous Z δ z)
  have wd (p : NormPlane) : 0<normTransverseRadius Z p^(-2-δ:ℝ) :=
    Real.rpow_pos_of_pos (norm_transverse_physical_radius_pos Z z p) _
  have pg (p : NormPlane) : 0<ψ p := mul_pos (f0 p) (wd p)
  have tf := (norm_transverse_actual_weight_integrable Z δ hZ hδ).const_mul C
  have Iψ : Integrable ψ := tf.mono' Cψ.aestronglyMeasurable
    (Eventually.of_forall (fun p=>by
      rw [Real.norm_eq_abs,abs_of_pos (pg p)]
      exact mul_le_mul_of_nonneg_right (big p) (wd p).le))
  exact ⟨Iψ,integral_pos_of_integrable_nonneg_nonzero (x:=(0:NormPlane)) Cψ Iψ
    (fun p=>(pg p).le) (pg 0).ne'⟩

end
end EMClassification
#print axioms EMClassification.norm_transverse_actual_weight_integrable
#print axioms EMClassification.norm_transverse_positive_actual_weighted_lapse

