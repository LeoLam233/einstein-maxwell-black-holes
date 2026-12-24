import integration_tod3.RecoveryActualStaticSameFieldHessianZero

/-! The source convention is F₂₀ᵢ=−N ∂ᵢu. The auxiliary field −Re F₂
has the plus sign of the static algebraic Hessian calculation, with
exactly the original stress. The physical field is never re-signed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Matrix Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_opposite_auxiliary_two_form_has_exactly_the_original_Einstein_stress
    (G F:Cov2) (z:E) (i j:Ix4):emStress G (fun y=> -(F y)) z i j=emStress G F z i j:=by
  have neg (a b:Ix4):raiseTwo G (fun y=> -(F y)) z a b= -raiseTwo G F z a b:=by
    simp [raiseTwo,Finset.sum_neg_distrib]
  simp [emStress,neg]

theorem kn_actual_on_a_true_spatial_normal_chart_the_negative_genuine_electric_wedge_gives_the_same_static_nonextreme_covariant_Hessian_zero
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2) (p N u:SpaceModel→ℝ)
    (hs:∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (ps:ContDiffOn ℝ ∞ p Ω) (ns:ContDiffOn ℝ ∞ N Ω) (us:ContDiffOn ℝ ∞ u Ω)
    (sy:∀y∈Ω,∀i j,h y i j=h y j i)
    (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Np:∀y∈Ω,0<N y) (z:E) (hz:actualRecoveryProductSpace z∈Ω)
    (h1:h (actualRecoveryProductSpace z)=1)
    (h0:∀d a b,normCutSpatialPartial (fun y=>h y a b) (actualRecoveryProductSpace z) d=0)
    (d:ℝ) (pd:0<d) (pp:0<p (actualRecoveryProductSpace z))
    (gap:p (actualRecoveryProductSpace z)^2-N (actualRecoveryProductSpace z)^2=d^2)
    (flat:∀i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j (actualRecoveryProductSpace z)=0)
    (harm:actualRecoveryDensityLaplace h u (actualRecoveryProductSpace z)=0)
    (dn:∀ᶠ y in 𝓝 (actualRecoveryProductSpace z),∀j,
      actualRecoveryLogDifferentialAxis N y j=p y*actualRecoveryLogDifferentialAxis u y j)
    (dp:∀j,actualRecoveryLogDifferentialAxis p (actualRecoveryProductSpace z) j=N (actualRecoveryProductSpace z)*actualRecoveryLogDifferentialAxis u (actualRecoveryProductSpace z) j)
    (F:Cov2) (ew:F z=actualRecoveryStaticElectricSlots (-(N (actualRecoveryProductSpace z))) (actualRecoveryLogDifferentialAxis u (actualRecoveryProductSpace z)))
    (Ein:∀i j,ricci (actualRecoveryStaticWritten (fun y=>N y^2) h) z i j=2*emStress (actualRecoveryStaticWritten (fun y=>N y^2) h) F z i j):
    actualRecoveryCovariantHessian h u (actualRecoveryProductSpace z)=0:=by
  apply actual_recovery_same_static_Einstein_Maxwell_forces_same_Hessian_zero Ω O h p N u hs ps ns us sy po Np z hz h1 h0 d pd pp gap flat harm dn dp (fun y=> -(F y))
  · simp [ew,actualRecoveryStaticElectricSlots]
  · intro a
    simp [ew,actualRecoveryStaticElectricSlots]
  · intro a
    simp [ew,actualRecoveryStaticElectricSlots]
  · intro a b
    simp [ew,actualRecoveryStaticElectricSlots]
  · intro i j
    rw [kn_actual_the_opposite_auxiliary_two_form_has_exactly_the_original_Einstein_stress]
    exact Ein i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_a_true_spatial_normal_chart_the_negative_genuine_electric_wedge_gives_the_same_static_nonextreme_covariant_Hessian_zero
