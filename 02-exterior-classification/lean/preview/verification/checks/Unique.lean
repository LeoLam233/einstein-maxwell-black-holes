import DOC_ACTUAL_DISTINGUISHED_ORBIT_END_UNIQUE
import DOC_ORIGINAL_ACTUAL_TAIL_R2
import RAY_ACTUAL_SPHERE_BOUNDARY
import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import TOD2_REALIZATION_ACTUAL_COORDINATE_SPHERE_TRUE_ANGULAR_COLUMNS_R3
import integration_tod3.RecoveryActualTwoRealHodgeChoicesDifferByOneGlobalSignEvenAtZeros
import integration_tod3.RecoveryActualOriginalADMChartProducesPublishedStationaryNormalization

/- Uniqueness issues that can be obscured by the several existential binders.
No choice of a solution, mass chart, orientation or model is added to H. -/
namespace EMClassification.C30RAudit
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def Counts (H : ClassificationInput (M:=M) (S:=S)) (k : ℕ) : Prop :=
  ∃ out : TopologicalEnd (OrbitSpace H.flow H.outside),
    IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out ∧
      Nonempty (Fin k ≃ InnerEnds H.flow H.outside out)

theorem same_k (H : ClassificationInput (M:=M) (S:=S))
    {k l : ℕ} (a : Counts H k) (b : Counts H l) : k=l := by
  obtain ⟨e,he,⟨f⟩⟩ := a
  obtain ⟨d,hd,⟨g⟩⟩ := b
  have eq := H.actualDistinguishedOrbitEnd_unique he hd
  subst d
  simpa using Fintype.card_congr (f.trans g.symm)

theorem unique_scale (H : ClassificationInput (M:=M) (S:=S)) :
    ∃! s : ℝ, NormalizesAtEnd H s := by
  obtain ⟨D,_,pos,eq⟩ :=
    Tod3.Recovery.actual_recovery_original_H_has_its_unique_admissible_stationary_scale H 0
  exact ⟨D.a⁻¹,pos,fun s hs => (eq s).mp hs⟩

theorem same_flux (H : ClassificationInput (M:=M) (S:=S))
    {D D' : MetricField M} {e b e' b' : ℝ}
    (c : ChargesFrom H D e b) (d : ChargesFrom H D' e' b') :
    b=b' ∧ (D=D' → e=e') := by
  obtain ⟨_,R,_,hR⟩ := c
  obtain ⟨_,S₀,_,hS⟩ := d
  let r := max R S₀ + 1
  have hr : R < r := (le_max_left R S₀).trans_lt (lt_add_one _)
  have hs : S₀ < r := (le_max_right R S₀).trans_lt (lt_add_one _)
  obtain ⟨he,hb⟩ := hR r hr
  obtain ⟨he',hb'⟩ := hS r hs
  refine ⟨hb.symm.trans hb', ?_⟩
  intro eq
  subst D'
  exact he.symm.trans he'

/-- A change of orientation is constrained on all D, even at a zero of F. -/
theorem actual_dual_sign_on_original_spheres (H : ClassificationInput (M:=M) (S:=S))
    {D V : MetricField M} (hD : ActualDualOn H.outside H.g H.F D)
    (hV : ActualDualOn H.outside H.g H.F V) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ ∀ r : ℝ, H.R < r →
      coordinateSphereFlux V H.selectedEnd.ι r = s * coordinateSphereFlux D H.selectedEnd.ι r := by
  let _ : PathConnectedSpace H.outside := H.outside_actualPathConnected
  have pc : IsPreconnected H.outside := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨q,hq⟩ := (isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace H.outside)).1
  obtain ⟨s,hs,sign⟩ :=
    Tod3.Recovery.actual_recovery_any_two_duals_of_same_physical_field_differ_only_by_one_global_sign
      H.outside H.actualOutside_isOpen pc q hq H.g H.F D V hD hV
  refine ⟨s,hs,?_⟩
  intro r hr
  let ι := H.selectedEnd.ι
  let y := fun θ φ : ℝ => ι (r • angularDirection θ φ)
  have inner (θ φ : ℝ) : y θ φ ∈ H.outside := by
    have rp := lt_trans (lt_trans H.selectedEnd.R₀_pos H.beyond_original_radius) hr
    have tail : y θ φ ∈ endTail ι H.R := by
      refine ⟨r • angularDirection θ φ, ?_,rfl⟩
      change H.R < ‖r • angularDirection θ φ‖
      rwa [norm_smul, ConverseGlue.original_actual_angular_direction_is_unit, mul_one,
        Real.norm_of_nonneg rp.le]
    exact H.saturation_inside ⟨0,_,tail,H.flow.zero _⟩
  let f := fun (B : MetricField M) (θ φ : ℝ) =>
    B (y θ φ) (velocity (fun t => y t φ) θ) (velocity (y θ) φ)
  have rel : f V = fun θ φ => s * f D θ φ := by
    funext θ φ
    exact sign _ (inner θ φ) _ _
  change (4*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..2*Real.pi, f V θ φ) =
    s * ((4*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..2*Real.pi, f D θ φ))
  rw [rel]
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem invariant_charge (H : ClassificationInput (M:=M) (S:=S))
    {e b e' b' : ℝ} (x : OriginalCharges H e b) (y : OriginalCharges H e' b') :
    b=b' ∧ (e'=e ∨ e'= -e) ∧ e^2+b^2=e'^2+b'^2 := by
  obtain ⟨D,x⟩ := x
  obtain ⟨V,y⟩ := y
  have hb := (same_flux H x y).1
  obtain ⟨s,hs,eq⟩ := actual_dual_sign_on_original_spheres H x.1 y.1
  obtain ⟨_,R,hR,rx⟩ := x
  obtain ⟨_,R',_,ry⟩ := y
  let r := max R R'+1
  have xr : R < r := (le_max_left R R').trans_lt (lt_add_one _)
  have yr : R' < r := (le_max_right R R').trans_lt (lt_add_one _)
  have hv := eq r (hR.trans_lt xr)
  rw [(rx r xr).1,(ry r yr).1] at hv
  refine ⟨hb,?_⟩
  rw [hv,hb]
  rcases hs with rfl|rfl <;> simp

#print axioms actual_dual_sign_on_original_spheres
#print axioms invariant_charge
#print axioms same_k
#print axioms unique_scale
#print axioms same_flux
end
end EMClassification.C30RAudit
