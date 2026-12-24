import integration_tod3.RecoveryActualParallelSpinTwoSidedEuclideanPatch
import integration_tod3.RecoveryActualConformalUnitSpinFromSameLimit

/-! It suffices to produce the smooth improved half-spin limit on one
original neighborhood, nonzero at its center alone. In particular the
local flattenings can use limits from different finite cores. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_recovery_local_flat_coordinates_from_same_improved_limit_at_center
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ) (q : SpaceModel→Spin)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Q : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (par : ∀ y∈Ω,∀ i,actualNativeSpinImprovedCov h u i q y=0)
    (x : SpaceModel) (hx : x∈Ω) (positive_at_center : 0<sqSpin (q x)) :
    let g := nativeSpinConformalMetric h (fun y=>Real.exp (u y))
    ∃ L : OpenPartialHomeomorph SpaceModel SpaceModel,x∈L.source ∧ L.source⊆Ω ∧
      (∀ z∈L.source,ContDiffAt ℝ ∞ L z ∧
        (actualNativeSpatialJacobian L z).transpose*actualNativeSpatialJacobian L z=g z) ∧
      (∀ z∈L.target,ContDiffAt ℝ ∞ L.symm z ∧ actualNativeSpatialMetricPull g L.symm z=1) := by
  intro g
  let d := fun a=>fderiv ℝ (fun y=>q y a) x
  have qs := (actual_sqSpin_fderiv q x d (fun a=>
    (((Q a).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)).1
  have yes : ∀ᶠ y in 𝓝 x,0<sqSpin (q y) := qs.continuousAt.eventually (Ioi_mem_nhds positive_at_center)
  have both : Ω∩{y | 0<sqSpin (q y)}∈𝓝 x := inter_mem (O.mem_nhds hx) yes
  obtain ⟨r,rp,rb⟩ := Metric.mem_nhds_iff.mp both
  let V := ball x r
  have vO : V⊆Ω := fun y hy=>(rb hy).1
  let E := actualNativeNormalizeSpinor (actualNativeSpinHalfConformal u q)
  have N := actual_recovery_unit_parallel_conformal_spin_from_same_original_limit V isOpen_ball h u q
    (fun a b=>(H a b).mono vO) (U.mono vO) (fun y hy=>S y (vO hy)) (fun y hy=>P y (vO hy))
    (fun a=>(Q a).mono vO) (fun y hy=>(rb hy).2) (fun y hy=>par y (vO hy))
  have Eaux : ContDiffOn ℝ ∞ (fun y=>(Real.exp (u y))^2) V :=
    (Real.contDiff_exp.comp_contDiffOn (U.mono vO)).pow 2
  have G (a b) : ContDiffOn ℝ ∞ (fun y=>g y a b) V := Eaux.mul ((H a b).mono vO)
  have Gs (y) (hy : y∈V) (a b) : g y a b=g y b a := by
    change (Real.exp (u y))^2*h y a b=(Real.exp (u y))^2*h y b a
    rw [S y (vO hy) a b]
  have Gp (y) (hy : y∈V) : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g y) v :=
    actual_native_spin_conformal_metric_positive _ _ (Real.exp_pos _) (P y (vO hy))
  obtain ⟨L,c,incl,fw,iv⟩ := actual_recovery_two_sided_Euclidean_patch_of_physical_parallel_spin
    V isOpen_ball g E G Gs Gp N.1 (fun y hy=>(N.2 y hy).1) (fun y hy=>(N.2 y hy).2) x (mem_ball_self rp)
  exact ⟨L,c,incl.trans vO,fw,iv⟩

#print axioms actual_recovery_local_flat_coordinates_from_same_improved_limit_at_center
end
end EMClassification.Tod3.Recovery
