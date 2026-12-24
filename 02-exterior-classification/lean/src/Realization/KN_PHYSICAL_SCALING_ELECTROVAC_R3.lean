import TOD2_REALIZATION_KN_PHYSICAL_SCALING_TRUE_STRESS_HODGE_R2
import integration_tod3.StationaryActualCoordinateEM

/-! Genuine constant scale covariance of the public EM predicate,
including both true exterior-form equations on the same scaled fields. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_EinsteinMaxwell_preserved_by_physical_scale
    (g F:Cov2) (O:Set SpaceTimeModel) (Oo:IsOpen O)
    (smoothG:∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
    (smoothF:∀ i j,ContDiffOn ℝ ∞ (fun z=>F z i j) O)
    (neg:∀ z∈O,(g z).det<0)
    (E:∀ z∈O,EinsteinMaxwellAt g F z)
    (M:ℝ) (M0:0<M) (y:SpaceTimeModel) (hy:y∈O) :
    EinsteinMaxwellAt (knScaleWrittenTensor (M^2) g) (knScaleWrittenTensor M F) y := by
  let G := knScaleWrittenTensor (M^2) g
  let B := knScaleWrittenTensor M F
  have U (z:SpaceTimeModel) (hz:z∈O) : IsUnit (g z).det := isUnit_iff_ne_zero.mpr (neg z hz).ne
  have reg (z:SpaceTimeModel) (hz:z∈O) (i j:Ix4) : DifferentiableAt ℝ (fun w=>g w i j) z :=
    (((smoothG i j) z hz).contDiffAt (Oo.mem_nhds hz)).differentiableAt (by simp)
  have df (i j:Ix4) : DifferentiableAt ℝ (fun z=>F z i j) y :=
    (((smoothF i j) y hy).contDiffAt (Oo.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨R,D,C⟩ := E y hy
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [kn_scaling_actual_Ricci_is_unchanged g O Oo y hy (M^2) (pow_ne_zero _ M0.ne') U reg,
      kn_physical_scale_actual_stress_is_unchanged g F y M M0.ne' (U y hy)]
    exact R i j
  · intro i j k
    have p (b c d:Ix4) : chartPartial (fun z=>B z c d) y b=M*chartPartial (fun z=>F z c d) y b :=
      kn_scaling_actual_chart_partial _ y M b (df c d)
    change exteriorDerivative B y i j k=0
    unfold exteriorDerivative
    simp only [p,←mul_add]
    rw [show chartPartial (fun z=>F z j k) y i+chartPartial (fun z=>F z k i) y j+
      chartPartial (fun z=>F z i j) y k=0 from D i j k,mul_zero]
  · intro i j k
    have q (c d:Ix4) : (fun z=>hodgeTwo G B z c d)=ᶠ[𝓝 y]
        (fun z=>M*hodgeTwo g F z c d) :=
      (show ∀ᶠ z in 𝓝 y,z∈O from Oo.mem_nhds hy).mono fun z hz=>
        kn_physical_scale_actual_hodge_same_volume g F z M M0 (neg z hz) c d
    have p (b c d:Ix4) : chartPartial (fun z=>hodgeTwo G B z c d) y b=
        M*chartPartial (fun z=>hodgeTwo g F z c d) y b := by
      unfold chartPartial
      rw [(q c d).fderiv_eq]
      exact kn_scaling_actual_chart_partial _ y M b
        (actual_hodge_chartSlot_differentiable g F O Oo smoothG smoothF neg y hy c d)
    change exteriorDerivative (hodgeTwo G B) y i j k=0
    unfold exteriorDerivative
    simp only [p,←mul_add]
    rw [show chartPartial (fun z=>hodgeTwo g F z j k) y i+
      chartPartial (fun z=>hodgeTwo g F z k i) y j+
      chartPartial (fun z=>hodgeTwo g F z i j) y k=0 from C i j k,mul_zero]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_EinsteinMaxwell_preserved_by_physical_scale
