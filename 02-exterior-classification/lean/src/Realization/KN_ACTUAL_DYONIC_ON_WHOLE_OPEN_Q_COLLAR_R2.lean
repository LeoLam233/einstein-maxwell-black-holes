import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_DYONIC_ELECTROVAC_R3

/-! Open four-dimensional collar version of the true radial
analytic continuation, recentered on the actual r₊ sphere at
every angular and stationary position. -/
namespace EMClassification.KNConverse
open Set
noncomputable section
set_option autoImplicit false

def knActualSignedQCollarOpen (P:Parameters) (ρ:ℝ) : Set SpaceTimeModel :=
  {x|axisRead 1 x∈Ioo (outer P-ρ) (outer P+ρ) ∧ 0<1-(axisRead 2 x)^2}

theorem kn_actual_signed_Q_collar_open (P:Parameters) (ρ:ℝ) :
    IsOpen (knActualSignedQCollarOpen P ρ) := by
  change IsOpen (((axisRead 1 : SpaceTimeModel→ℝ) ⁻¹' Ioo (outer P-ρ) (outer P+ρ))∩
    {x|0<1-(axisRead 2 x)^2})
  exact (isOpen_Ioo.preimage (axisRead 1).continuous).inter
    (isOpen_lt continuous_const (continuous_const.sub ((axisRead 2).continuous.pow 2)))

theorem kn_actual_signed_q_collar_dyonic_electrovac_on_open_set
    (P:Parameters) (ε Qe Qm ρ:ℝ) (he:ε^2=1)
    (ρ0:0<ρ) (ρp:ρ<outer P) :
    ∀x∈knActualSignedQCollarOpen P ρ,
      EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knActualSignedQDyonic P ε Qe Qm) x := by
  intro x hx
  let d := axisRead 1 x-outer P
  let u := knActualSignedQRootLine x (-d)
  have rz : axisRead 1 u=outer P := by
    unfold u
    rw [(kn_actual_signed_Q_root_line_reads_radial x (-d)).1]
    unfold d
    ring
  have sz : 0<1-(axisRead 2 u)^2 := by
    unfold u
    rw [(kn_actual_signed_Q_root_line_reads_radial x (-d)).2]
    exact hx.2
  have δ : d∈Ioo (-ρ) ρ := ⟨by unfold d;linarith only [hx.1.1],by unfold d;linarith only [hx.1.2]⟩
  have E : knActualSignedQRootLine u d=x := by
    change (x+(-d) • eAxis 1)+d • eAxis 1=x
    rw [add_assoc,←add_smul,neg_add_cancel,zero_smul,add_zero]
  rw [←E]
  exact kn_actual_signed_Q_true_dyonic_electrovac_through_root P ε Qe Qm he u ρ ρ0 ρp rz sz d δ

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_q_collar_dyonic_electrovac_on_open_set