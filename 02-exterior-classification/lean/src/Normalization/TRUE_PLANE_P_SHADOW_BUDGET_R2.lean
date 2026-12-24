import TOD2_NORM_SAME_PLANE_POSITIVE_LAPSE_L2_ROWS
import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2

/-! All lapse shadow quantities in (2.18) are finite and
charged to one and the same strictly positive P.
The A/R and D integrability use their actual radial decay. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 4100000

theorem norm_true_physical_plane_positive_P_and_shadow_energies
    (Z δ K:ℝ) (z1:1≤Z) (d:0<δ) (k:1≤K)
    (f G D:NormPlane→ℝ) (grad A:NormPlane→NormPlane)
    (fc:Continuous f) (gc:Continuous G) (dc:Continuous D) (hc:Continuous grad) (ac:Continuous A)
    (fp:∀x,0<f x) (fb:∀x,f x≤K)
    (Gp:∀x,|G x|≤K*normTransverseRadius Z x^(-1-δ/2:ℝ)*Real.sqrt (f x))
    (Dp:∀x,|D x|≤K*normTransverseRadius Z x^(-1-δ:ℝ))
    (Hp:∀x,‖grad x‖≤K*normTransverseRadius Z x^(-1-δ/2:ℝ)*Real.sqrt (f x))
    (Fp:∀x,f x/normTransverseRadius Z x≤K*normTransverseRadius Z x^(-1-δ/2:ℝ)*Real.sqrt (f x))
    (Ap:∀x,‖A x‖≤K*normTransverseRadius Z x^(-δ:ℝ)) :
    let R := normTransverseRadius Z
    let p := fun x=>R x^(-1-δ/2:ℝ)*Real.sqrt (f x)
    let P := normPhysicalPlaneL2 p
    let P₂ := ∫x,f x*normTransverseWeight Z δ x
    (Integrable (fun x=>p x^2) ∧ P^2=P₂ ∧ 0<P₂) ∧
    (Integrable (fun x=>G x^2) ∧ normPhysicalPlaneL2 G≤K*P) ∧
    (Integrable (fun x=>‖grad x‖^2) ∧ normPhysicalPlaneL2 (fun x=>‖grad x‖)≤K*P) ∧
    (Integrable (fun x=>(f x/R x)^2) ∧ normPhysicalPlaneL2 (fun x=>f x/R x)≤K*P) ∧
    Integrable (fun x=>D x^2) ∧ Integrable (fun x=>(‖A x‖/R x)^2) := by
  intro R p P P₂
  have k0 : 0≤K := zero_le_one.trans k
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have rp (x:NormPlane) : 0<R x := norm_transverse_physical_radius_pos Z z0 x
  obtain ⟨fr,pr⟩ := norm_transverse_positive_actual_weighted_lapse Z δ K z1 d k0 f fc fp fb
  have fi : Integrable (fun x=>f x*normTransverseWeight Z δ x) := fr
  have pp : 0<P₂ := pr
  have S (x:NormPlane) : p x^2=f x*normTransverseWeight Z δ x := by
    unfold p
    rw [mul_pow,Real.sq_sqrt (fp x).le,norm_transverse_exact_square_weight Z δ z0]
    exact mul_comm _ _
  have I : Integrable (fun x=>p x^2) := by simpa only [S] using fi
  have Pexact : P^2=P₂ := by unfold P P₂;rw [norm_physical_plane_l2_sq];simp only [S]
  have pn (x:NormPlane) : 0≤p x := mul_nonneg (Real.rpow_nonneg (rp x).le _) (Real.sqrt_nonneg _)
  have pay (g:NormPlane→ℝ) (gc:Continuous g) (h:∀x,|g x|≤K*p x) :=
    norm_same_plane_L2_shadow g p gc.aestronglyMeasurable I K k0
      (fun x=>by rw [abs_of_nonneg (pn x)];exact h x)
  have g (x:NormPlane) : |G x|≤K*p x := (Gp x).trans_eq (by unfold p;ring)
  have h (x:NormPlane) : |‖grad x‖|≤K*p x := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (Hp x).trans_eq (by unfold p;ring)
  have fG (x:NormPlane) : |f x/R x|≤K*p x := by
    rw [abs_of_pos (div_pos (fp x) (rp x))]
    exact (Fp x).trans_eq (by unfold p;ring)
  have ID := norm_transverse_real_square_integrable Z (2*δ) K z1 (by positivity) k0 D dc
    (by simpa only [show -1-2*δ/2=(-1-δ:ℝ) by ring] using Dp)
  have IA := norm_transverse_real_square_integrable Z (2*δ) K z1 (by positivity) k0
    (fun x=>‖A x‖/R x) (ac.norm.div (norm_transverse_physical_radius_continuous Z) (fun x=>(rp x).ne'))
    (by
      intro x
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (rp x).le)]
      refine (div_le_div_of_nonneg_right (Ap x) (rp x).le).trans_eq ?_
      rw [div_eq_mul_inv,mul_assoc,←Real.rpow_neg_one,←Real.rpow_add (rp x)]
      congr 2
      ring)
  exact ⟨⟨I,Pexact,pp⟩,pay G gc g,pay (fun x=>‖grad x‖) hc.norm h,
    pay (fun x=>f x/R x) (fc.div (norm_transverse_physical_radius_continuous Z) (fun x=>(rp x).ne')) fG,ID,IA⟩

end
end EMClassification
#print axioms EMClassification.norm_true_physical_plane_positive_P_and_shadow_energies
