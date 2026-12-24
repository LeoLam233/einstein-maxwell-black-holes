import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_FARADAY_SLOT_IDENTITY_R4
import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_DIFFERENTIAL_BIJECTIVE_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY

/-! The actual nonpolar q-chart spreads both true physical
tensors, on their native tangent bundles, including through the
original radial root. The smooth solved tensors are the same two. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace Matrix
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation "E" => SpaceTimeModel

theorem kn_actual_Q_native_radial_product_pulls_both_physical_fields
    (P:Parameters) (ε Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (eps:ε^2=1) (ρ0:0<ρ) (ρp:ρ<outer P) :
    let U:=knSignedOpenRadial (outer P-ρ) (outer P+ρ)
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ (z:knActualNativeQRoom U) (i j:Ix4),
      let f:=knActualNativeQProductMap U
      let u:=mfderiv STModel STModel f z (eAxis i)
      let v:=mfderiv STModel STModel f z (eAxis j)
      knActualNativeSignedMetric P U ε (f z) u v=knOriginalSignedQMetric P ε z.val i j ∧
      knActualNativeOpenFaraday P U Qe Qm (f z) u v=knActualExplicitQFaraday P.spin Qe Qm z.val i j := by
  intro U
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀ (z:knActualNativeQRoom U) (i j:Ix4),_
  intro z i j f u v
  have Z := kn_actual_native_Q_product_differential_has_its_own_true_five_slots U
  have ⟨G,F⟩ := kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns
    P U ε Qe Qm (f z) u v
  have room : z.val∈knActualSignedQCollarOpen P ρ := by
    refine ⟨z.property.1,?_⟩
    have p:=z.property.2
    nlinarith only [mul_pos (sub_pos.mpr p.2) (show 0<1+axisRead 2 z.val by linarith only [p.1])]
  have rp : 0<axisRead 1 z.val := by linarith only [room.1.1,ρp]
  rw [Z z (eAxis i),Z z (eAxis j)] at G F
  refine ⟨G.trans (kn_native_Q_whole_signed_metric_matches_true_signed_written_rows
      P ε z.val rp z.property.2 i j),?_⟩
  exact F.trans ((kn_native_Q_whole_signed_Faraday_matches_true_written_pencil_axes
    P ε Qe Qm ρ C eps ρ0 ρp z.val room z.property.2 i j).trans
    ((congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j)
      (kn_actual_explicit_Q_pencil_equals_original_signed_charge_through_the_same_root
        P ε Qe Qm ρ C eps ρ0 ρp z.val room)).symm))

theorem kn_actual_Q_original_solved_tensor_flags
    (P:Parameters) (ε Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (eps:ε^2=1) (ρ0:0<ρ) (ρp:ρ<outer P) :
    let Ω:=knActualSignedQCollarOpen P ρ
    let g:=knOriginalSignedQMetric P ε
    let F:=knActualExplicitQFaraday P.spin Qe Qm
    (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) Ω)∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) Ω)∧
    (∀z,(g z).transpose=g z)∧
    (∀z,(F z).transpose= -F z)∧
    (∀z∈Ω,(g z).det<0)∧
    ∀z∈Ω,EinsteinMaxwellAt g F z := by
  intro Ω g F
  have Rp (z:E) (Z:z∈Ω) : 0<axisRead 1 z:=by linarith only [Z.1.1,ρp]
  have gS (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>g z i j) Ω :=
    fun z Z=>(kn_actual_signed_Q_analytic_slots P ε z (Rp z Z) Z.2 i j).contDiffAt.contDiffWithinAt
  have FS (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>F z i j) Ω :=
    fun z Z=>(kn_actual_explicit_Q_native_rational_pencil_analytic P.spin Qe Qm z
      (Rp z Z) i j).contDiffAt.contDiffWithinAt
  have gs (z:E) : (g z).transpose=g z := by
    let r:=axisRead 1 z
    let S:=1-(axisRead 2 z)^2
    let L:=knOriginalSignedQFrame P r S
    let B:=knOriginalSignedQFrameMetric P ε r S
    have BS:B.transpose=B := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    change (L.transpose*B*L).transpose=L.transpose*B*L
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,BS,Matrix.mul_assoc]
  have as (z:E) : (F z).transpose= -F z := by
    ext i j
    change F z j i= -F z i j
    unfold F knActualExplicitQFaraday knActualQWedge
    ring
  have gn (z:E) (Z:z∈Ω) : (g z).det<0 := by
    change (knOriginalSignedQMetric P ε z).det<0
    rw [kn_actual_signed_q_metric_det P ε z eps Z.2 (Rp z Z)]
    exact neg_neg_of_pos (pow_pos (kn_actual_Q_positiveSigma P z (Rp z Z)) 2)
  have E₀ (z:E) (Z:z∈Ω) : EinsteinMaxwellAt g F z := by
    apply (converse_actual_electrovac_rewrites_same_open_overlap g F g (knActualSignedQDyonic P ε Qe Qm)
      Ω (kn_actual_signed_Q_collar_open P ρ) (fun _ _=>rfl)
      (kn_actual_explicit_Q_pencil_equals_original_signed_charge_through_the_same_root P ε Qe Qm ρ C eps ρ0 ρp)
      z Z).2
    exact kn_actual_signed_q_collar_dyonic_electrovac_on_open_set P ε Qe Qm ρ eps ρ0 ρp z Z
  exact ⟨gS,FS,gs,as,gn,E₀⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_Q_native_radial_product_pulls_both_physical_fields
#print axioms EMClassification.KNConverse.kn_actual_Q_original_solved_tensor_flags
