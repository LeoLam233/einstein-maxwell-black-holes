import C30RSeat03CornerMatrix

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix
namespace EMClassification.Tod4
noncomputable section

def c30rRindlerRadialSlope (b : ℝ) : GraphSlopeField :=
  fun _ i => if i=0 then b else 0

/-- A pointwise statement about the actual graph flux and the actual metric
declared on the collar.  The screen is not assumed diagonal.  In particular,
all angular rows vanish, with the radial row having the sign of b. -/
theorem c30r_Rindler_real_four_metric_pays_density_pressure_and_all_three_true_flux_rows
    (G : Cov2) (x : SpaceTimeModel) (C κ ρ b : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)
    (c : 0<C) (k : 0<κ) (r : 0<ρ) (hn : 0<h.det)
    (model : G x=c30rRindlerCov C κ ρ h) (sp : 0<1-(κ*ρ*b)^2) :
    chartVolumeDensity G x=C*κ*ρ*Real.sqrt h.det ∧
    stationaryGraphPressure G (c30rRindlerRadialSlope b) x=(1-(κ*ρ*b)^2)/(C*(κ*ρ)^2) ∧
    ∀ i : Ix3,stationaryGraphSpatialFlux G (c30rRindlerRadialSlope b) x i=
      if i=0 then (Real.sqrt C*Real.sqrt h.det)*κ^2*ρ^2*b/Real.sqrt (1-(κ*ρ*b)^2) else 0 := by
  obtain ⟨qt,qr⟩ := c30r_Rindler_two_inverse_columns C κ ρ h c k r hn
  have d : (G x).det= -(C^2*κ^2*ρ^2*h.det) := by
    rw [model,c30r_Rindler_determinant_read_of_original_normal_and_screen]
  have neg : (G x).det<0 := by rw [d]; exact neg_neg_of_pos (by positivity)
  have den : Real.sqrt (-(G x).det)=C*κ*ρ*Real.sqrt h.det := by
    rw [d,neg_neg,show C^2*κ^2*ρ^2*h.det=(C*κ*ρ)^2*h.det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have t (i : Ix4) : (G x)⁻¹ i 0=(if i=0 then -(1/(C*κ^2*ρ^2)) else 0) := by
    rw [model]; exact qt i
  have q (i : Ix4) : (G x)⁻¹ i 1=(if i=1 then (1/C) else 0) := by
    rw [model]; exact qr i
  have pres : stationaryGraphPressure G (c30rRindlerRadialSlope b) x=(1-(κ*ρ*b)^2)/(C*(κ*ρ)^2) := by
    unfold stationaryGraphPressure
    simp [Fin.sum_univ_three,c30rRindlerRadialSlope,t,q]
    <;> field_simp [c.ne',k.ne',r.ne'] <;> ring
  refine ⟨?_,pres,?_⟩
  · change Real.sqrt |(G x).det|=_
    rwa [abs_of_neg neg]
  intro i
  rw [stationaryGraphFlux_original_formula G _ x i neg,den,pres]
  have root : Real.sqrt ((1-(κ*ρ*b)^2)/(C*(κ*ρ)^2))=
      Real.sqrt (1-(κ*ρ*b)^2)/(Real.sqrt C*(κ*ρ)) := by
    rw [Real.sqrt_div sp.le,Real.sqrt_mul c.le,Real.sqrt_sq (by positivity)]
  rw [root]
  fin_cases i
  · simp [Fin.sum_univ_three,c30rRindlerRadialSlope,t,q]
    <;> field_simp [c.ne',k.ne',r.ne',(Real.sqrt_pos.mpr c).ne',(Real.sqrt_pos.mpr sp).ne']
    <;> ring
  · simp [Fin.sum_univ_three,c30rRindlerRadialSlope,t,q]
  · simp [Fin.sum_univ_three,c30rRindlerRadialSlope,t,q]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_Rindler_real_four_metric_pays_density_pressure_and_all_three_true_flux_rows
