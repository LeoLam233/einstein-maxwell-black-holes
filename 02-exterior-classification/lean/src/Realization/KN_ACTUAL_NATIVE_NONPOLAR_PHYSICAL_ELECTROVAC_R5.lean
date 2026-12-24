import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_PHYSICAL_TWO_TANGENT_FIELDS_R2
import TOD2_REALIZATION_ACTUAL_WRITTEN_OPEN_MODEL_ONE_FIXED_ROOM_R3
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_FROM_SAME_SMOOTH_INVERSE_GERM_R2

/-! The real signed KN model satisfies the source Einstein-Maxwell
system in *any* actual receiving chart at a nonpolar point,
including both sides of the true radius root. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace ConverseGlue EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_same_nonpolar_signed_fields_solve_in_any_original_atlas_chart
    (P:Parameters) (ε Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (eps:ε^2=1) (ρ0:0<ρ) (ρp:ρ<outer P) :
    let U:=knSignedOpenRadial (outer P-ρ) (outer P+ρ)
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ (p:KNTrueOpenProduct U) (y:E),y∈(extChartAt STModel p).target→
      |((extChartAt STModel p).symm y).2.2.val 2|<1→
      EinsteinMaxwellAt (coordTensor (knActualNativeSignedMetric P U ε) p)
        (coordTensor (knActualNativeOpenFaraday P U Qe Qm) p) y := by
  intro U
  let X:=KNTrueOpenProduct U
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀(p:X) (y:E),_
  intro p y Y Q
  let D:=knActualNativeQRoom U
  let f:=knActualNativeQProductMap U
  let e:=extChartAt STModel p
  let g:=knActualNativeSignedMetric P U ε
  let F:=knActualNativeOpenFaraday P U Qe Qm
  obtain ⟨x,hx⟩:=kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point U (e.symm y) Q
  have hx₀ : f x=e.symm y:=hx
  have X₀ : f x∈e.source := by rw [hx₀];exact e.map_target Y
  have X₁ : e (f x)=y := (congrArg e hx₀).trans (e.right_inv Y)
  have S : ContMDiff STModel STModel ∞ f:=kn_actual_Q_into_true_native_atlas_is_smooth U
  have J : ∀x:D,Bijective (mfderiv STModel STModel f x):=
    kn_actual_native_Q_product_differential_is_bijective U
  let a:=extChartAt STModel x
  let W:=e∘f∘a.symm
  obtain ⟨O,op,XO,OT,OD,SW,JW,pull⟩:=
    actual_open_model_fixed_written_room_has_true_chart_Jacobian_and_tensors D f x p S X₀ J
  obtain ⟨B,matchW,_,yT,invX,_⟩:=
    actual_open_model_map_with_true_tangent_inverse_has_smooth_written_inverse D f x p S X₀ (J x)
  have YB : y∈B.target:=X₁ ▸ yT
  have BY : B.symm y=x.val:=X₁ ▸ invX
  have A₀ : ∀ᶠ z in 𝓝 y,z∈B.target:=B.open_target.mem_nhds YB
  have C₀ : ContinuousAt (B.symm:E→E) y:=B.continuousOn_symm.continuousAt A₀
  have BO : B.symm y∈O:=BY.symm ▸ XO
  obtain ⟨δ,d0,dN⟩ := Metric.mem_nhds_iff.mp
    (A₀.and (C₀.eventually (op.mem_nhds BO)))
  let V:=Metric.ball y δ
  have hr (z:E) (Z:z∈O) : z∈knActualSignedQCollarOpen P ρ := by
    have xD:=OD Z
    have q:=xD.2
    refine ⟨xD.1,?_⟩
    nlinarith only [mul_pos (sub_pos.mpr q.2) (show 0<1+axisRead 2 z by linarith only [q.1])]
  let g₀:=knOriginalSignedQMetric P ε
  let F₀:=knActualExplicitQFaraday P.spin Qe Qm
  have GF (z:E) (Z:z∈O) :
      actualCoordinatePull W (coordTensor g p) z=g₀ z ∧
      actualCoordinatePull W (coordTensor F p) z=F₀ z := by
    have h : (a.symm z).val=z:=
      (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns D x z (OT Z) 0).1
    constructor
    · ext i j
      exact (pull g z Z i j).trans ((kn_actual_Q_native_radial_product_pulls_both_physical_fields
        P ε Qe Qm ρ C eps ρ0 ρp (a.symm z) i j).1.trans
          (congrArg (fun z:E=>g₀ z i j) h))
    · ext i j
      exact (pull F z Z i j).trans ((kn_actual_Q_native_radial_product_pulls_both_physical_fields
        P ε Qe Qm ρ C eps ρ0 ρp (a.symm z) i j).2.trans
          (congrArg (fun z:E=>F₀ z i j) h))
  obtain ⟨GS,FS,SG,AF,GN,EQ⟩:=kn_actual_Q_original_solved_tensor_flags P ε Qe Qm ρ C eps ρ0 ρp
  exact actual_receiving_electrovac_from_same_source_inverse_and_two_open_pulls W B matchW O V op
    Metric.isOpen_ball (fun z Z=>(dN Z).1) (fun z Z=>(dN Z).2) SW JW
    (coordTensor g p) (coordTensor F p) g₀ F₀
    (fun z Z=>(GF z Z).1) (fun z Z=>(GF z Z).2)
    (fun i j=>(GS i j).mono hr) (fun i j=>(FS i j).mono hr) SG
    (fun z _=>AF z) (fun z Z=>GN z (hr z Z)) (fun z Z=>EQ z (hr z Z)) y (Metric.mem_ball_self d0)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_same_nonpolar_signed_fields_solve_in_any_original_atlas_chart
