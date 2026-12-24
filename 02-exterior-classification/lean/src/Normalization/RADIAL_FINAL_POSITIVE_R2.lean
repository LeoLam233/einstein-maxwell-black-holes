import TOD2_NORM_PLANAR_DIV_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! End of C30R §2. The positive integral is the same
physical lapse on the same untruncated transverse plane.
Bounding the lower-order divergence by the same native
weight yields a contradiction after choosing one large Z. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3300
set_option maxHeartbeats 2800000

def normTransverseRadius (Z : ℝ) (x : NormPlane) : ℝ := Real.sqrt (Z^2+x.1^2+x.2^2)

def normTransverseWeight (Z δ : ℝ) (x : NormPlane) : ℝ := (normTransverseRadius Z x)^(-2-δ:ℝ)

theorem norm_transverse_radius_positive (Z : ℝ) (hZ : 0<Z) (x : NormPlane) :
    0<normTransverseRadius Z x :=
  Real.sqrt_pos.mpr (by nlinarith only [sq_pos_of_pos hZ,sq_nonneg x.1,sq_nonneg x.2])

theorem norm_transverse_weight_continuous (Z δ : ℝ) (hZ : 0<Z) :
    Continuous (normTransverseWeight Z δ) := by
  let P : NormPlane→ℝ := fun x=>Z^2+x.1^2+x.2^2
  have hP : Continuous P := (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (Real.continuous_sqrt.comp hP).continuousAt.rpow_const
    (Or.inl (norm_transverse_radius_positive Z hZ x).ne')

theorem norm_original_transverse_positive_lapse_weight
    (f : NormPlane→ℝ) (Z δ : ℝ) (hZ : 0<Z)
    (hf : Continuous f) (pos : ∀x,0<f x)
    (hin : Integrable (fun x=>f x*normTransverseWeight Z δ x)) :
    0<∫x,f x*normTransverseWeight Z δ x := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=((0:ℝ),(0:ℝ)))
    (hf.mul (norm_transverse_weight_continuous Z δ hZ)) hin
  · intro x
    exact (mul_pos (pos x) (Real.rpow_pos_of_pos (norm_transverse_radius_positive Z hZ x) _)).le
  · exact (mul_pos (pos _) (Real.rpow_pos_of_pos (norm_transverse_radius_positive Z hZ _) _)).ne'

theorem norm_original_one_transverse_plane_radial_lower
    (f g : NormPlane→ℝ) (Z δ K C : ℝ) (hZ : 0<Z)
    (hf : Continuous f) (hg : Continuous g) (pos : ∀x,0<f x)
    (hin : Integrable (fun x=>f x*normTransverseWeight Z δ x))
    (priced : ∀x,|g x-δ*Z^δ*normTransverseWeight Z δ x|≤K*normTransverseWeight Z δ x)
    (upper : |∫x,f x*g x|≤C*(∫x,f x*normTransverseWeight Z δ x)) :
    δ*Z^δ≤K+C := by
  let w := normTransverseWeight Z δ
  let A := δ*Z^δ
  have w₀ (x : NormPlane) : 0≤w x :=
    (Real.rpow_pos_of_pos (norm_transverse_radius_positive Z hZ x) _).le
  have H : Integrable (fun x=>f x*g x) := by
    refine (hin.const_mul (|A|+K)).mono' (hf.mul hg).aestronglyMeasurable (Eventually.of_forall fun x=>?_ )
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pos x)]
    have q : |g x|≤(|A|+K)*w x := by
      calc
        _ = |(g x-A*w x)+A*w x| := by rw [sub_add_cancel]
        _ ≤ |g x-A*w x|+|A*w x| := abs_add_le _ _
        _ ≤ K*w x+|A| *w x := by
          rw [abs_mul,abs_of_nonneg (w₀ x)]
          exact add_le_add (priced x) le_rfl
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left q (pos x).le).trans_eq (by ring)
  have L (x : NormPlane) : (A-K)*(f x*w x)≤f x*g x := by
    have U := (abs_le.mp (priced x)).1
    have p : (A-K)*w x≤g x := by change -(K*w x)≤g x-A*w x at U; linarith only [U]
    calc
      _ = f x*((A-K)*w x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p (pos x).le
  have I := integral_mono (hin.const_mul (A-K)) H L
  rw [integral_const_mul] at I
  have up := (le_abs_self (∫x,f x*g x)).trans upper
  have p := norm_original_transverse_positive_lapse_weight f Z δ hZ hf pos hin
  have t := (le_of_mul_le_mul_right (I.trans up) p)
  dsimp [A] at t
  linarith only [t]

theorem norm_original_uniform_radial_lower_rules_out_null
    (f g : ℝ→NormPlane→ℝ) (Z₀ δ K C : ℝ) (hδ : 0<δ)
    (budget : ∀Z:ℝ, Z₀≤Z→0<Z→
      Continuous (f Z) ∧ Continuous (g Z) ∧ (∀x,0<f Z x) ∧
      Integrable (fun x=>f Z x*normTransverseWeight Z δ x) ∧
      (∀x,|g Z x-δ*Z^δ*normTransverseWeight Z δ x|≤K*normTransverseWeight Z δ x) ∧
      |∫x,f Z x*g Z x|≤C*(∫x,f Z x*normTransverseWeight Z δ x)) : False := by
  have Q : ∀ᶠ Z:ℝ in atTop,(K+C)/δ+1≤Z^δ :=
    (_root_.tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop ((K+C)/δ+1))
  obtain ⟨z,hz⟩ := eventually_atTop.mp Q
  let Z := max 1 (max Z₀ z)
  have Z0 : 0<Z := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨fct,gct,pos,hi,H,U⟩ := budget Z ((le_max_left _ _).trans (le_max_right _ _)) Z0
  have x := norm_original_one_transverse_plane_radial_lower (f Z) (g Z) Z δ K C Z0 fct gct pos hi H U
  have y := hz Z ((le_max_right _ _).trans (le_max_right _ _))
  have p : K+C+δ≤δ*Z^δ := by
    have h := mul_le_mul_of_nonneg_left y hδ.le
    have E : δ*((K+C)/δ+1)=K+C+δ := by field_simp [hδ.ne']
    exact E ▸ h
  linarith only [x,p,hδ]

end
end EMClassification
#print axioms EMClassification.norm_original_transverse_positive_lapse_weight
#print axioms EMClassification.norm_original_one_transverse_plane_radial_lower
#print axioms EMClassification.norm_original_uniform_radial_lower_rules_out_null
