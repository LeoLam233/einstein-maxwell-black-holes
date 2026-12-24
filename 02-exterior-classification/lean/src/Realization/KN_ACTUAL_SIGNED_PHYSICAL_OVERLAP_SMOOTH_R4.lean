import TOD2_REALIZATION_KN_ACTUAL_PRODUCT_ATLAS_TUPLE_READ_R2

/-! The very same signed collar transition is smooth on its
original open overlap, in both directions. The six sphere
charts read the full physical tau/r/rotation map. -/
namespace EMClassification.KNConverse
open Set TopologicalSpace Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem kn_actual_product_smooth_from_signed_written_fields
    (P:Parameters) (σ:ℝ) (U V:Opens ℝ)
    (f:(ℝ×U×KNUnitDirection)→(ℝ×V×KNUnitDirection))
    (S:Set (ℝ×U×KNUnitDirection)) (So:IsOpen S) (Fc:ContinuousOn f S)
    (Radius:∀p∈S,outer P<p.2.1.val)
    (Written:∀p∈S,∀ (i j:Fin 3) (b c:Bool),
      p.2.2∈(knActualSphereHemisphereChart i b).source →
      ((f p).1,(f p).2.1.val,knActualSphereHemisphereChart j c (f p).2.2)=
        knOriginalWrittenSignedFull P σ i j b c (p.1,p.2.1.val,knActualSphereHemisphereChart i b p.2.2)) :
    let _ : ChartedSpace KNFourProductModel (ℝ×U×KNUnitDirection) := knActualCarrierCharts U
    let _ : ChartedSpace KNFourProductModel (ℝ×V×KNUnitDirection) := knActualCarrierCharts V
    ContMDiffOn (modelWithCornersSelf ℝ KNFourProductModel) (modelWithCornersSelf ℝ KNFourProductModel) ∞ f S := by
  let _ : ChartedSpace KNFourProductModel (ℝ×U×KNUnitDirection) := knActualCarrierCharts U
  let _ : ChartedSpace KNFourProductModel (ℝ×V×KNUnitDirection) := knActualCarrierCharts V
  apply kn_actual_smooth_on_open_from_own_written_germs f S So Fc
  intro p hp
  obtain ⟨i,b,ps,Is⟩ := knActualProduct_chart_reads_original_tuple U p
  obtain ⟨j,c,_,Js⟩ := knActualProduct_chart_reads_original_tuple V (f p)
  let a := chartAt KNFourProductModel p
  let q0 := a p
  let g := knOriginalWrittenSignedFull P σ i j b c
  have pa : p∈a.source := mem_chart_source KNFourProductModel p
  have qa : q0∈a.target := a.map_source pa
  have aC : ContinuousAt a.symm q0 := (a.symm.continuousOn q0 qa).continuousAt (a.open_target.mem_nhds qa)
  have A : Tendsto a.symm (𝓝 q0) (𝓝 p) := by
    have H := aC.tendsto
    rwa [show a.symm q0=p from a.left_inv pa] at H
  let sphere := knActualSphereHemisphereChart i b
  have C : Tendsto (fun z=>(a.symm z).2.2) (𝓝 q0) (𝓝 p.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp A
  have R : q0∈{z:KNFourProductModel|outer P<z.2.1 ∧ z.2.2∈originalPoleDisk} := by
    change outer P<(a p).2.1 ∧ (a p).2.2∈originalPoleDisk
    rw [Is p]
    refine ⟨Radius p hp,?_⟩
    have B := sphere.map_source ps
    change knActualSphereHemisphereChart i b p.2.2∈(knActualSphereHemisphereChart i b).target at B
    rwa [kn_actual_hemisphere_rotation_target_eq] at B
  have O : IsOpen {z:KNFourProductModel|outer P<z.2.1 ∧ z.2.2∈originalPoleDisk} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (kn_original_pole_disk_open.preimage (continuous_snd.comp continuous_snd))
  have D : ContDiffAt ℝ ∞ g q0 :=
    (kn_actual_signed_full_product_smooth_on_actual_overlap P σ i j b c).contDiffAt (O.mem_nhds R)
  refine ⟨g,D,?_⟩
  filter_upwards [a.open_target.mem_nhds qa,A (So.mem_nhds hp),C (sphere.open_source.mem_nhds ps)] with z hz hS hs
  let x := a.symm z
  change chartAt KNFourProductModel (f p) (f x)=g z
  rw [Js (f x),Written x hS i j b c hs,←Is x]
  exact congrArg g (a.right_inv hz)

theorem kn_actual_same_signed_collar_transition_smooth
    (P:Parameters) (s lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi) := knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let e := knOriginalSphericalCollarTransition P s lo hi hl hh
    let I := modelWithCornersSelf ℝ KNFourProductModel
    ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target := by
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi) := knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let e := knOriginalSphericalCollarTransition P s lo hi hl hh
  let I := modelWithCornersSelf ℝ KNFourProductModel
  change ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target
  constructor
  · apply kn_actual_product_smooth_from_signed_written_fields P s (knSignedOpenRadial lo hi)
      (knExteriorOpenRadial P) e e.source e.open_source e.continuousOn
    · intro p hp
      exact hp
    · intro p hp i j b c H
      exact kn_actual_signed_full_product_reads_original_forward P s lo hi i j b c p hp H
  · apply kn_actual_product_smooth_from_signed_written_fields P (-s) (knExteriorOpenRadial P)
      (knSignedOpenRadial lo hi) e.symm e.target e.open_target e.symm.continuousOn
    · intro p _
      exact p.2.1.property
    · intro p hp i j b c H
      exact kn_actual_signed_full_product_reads_original_inverse P s lo hi hl hh i j b c p hp H

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_signed_collar_transition_smooth
