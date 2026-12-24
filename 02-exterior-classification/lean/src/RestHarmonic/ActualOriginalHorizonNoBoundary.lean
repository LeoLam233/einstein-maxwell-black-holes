import integration_tod3.RestActualAmbientBoundaryProper
import INPUT_FOUNDATION

/-! Apply the first-boundary comparison to the *original*
standard exterior. The normal box is produced from the original
physical metric and the required boundary point is the input
hypothesis, not a boundary of an auxiliary truncated domain. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def restMassActualOriginalAmbientOpenChart (p : M) : OpenPartialHomeomorph M SpaceTimeModel where
  toPartialEquiv := extChartAt STModel p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt p
  continuousOn_invFun := continuousOn_extChartAt_symm p

theorem rest_mass_actual_original_horizon_excludes_proper_speed_envelope
    (H : ClassificationInput (M:=M) (S:=S)) (clock radial : M→ℝ) (R : ℝ)
    (proper : ∀ a c d : ℝ,IsCompact (H.outside∩{y | |clock y-a|≤c ∧ radial y≤d}))
    (speed : ∀ (p : M) (c : ℝ→GeodesicState),
      TrueGeodesicArc (coordTensor H.g p) (extChartAt STModel p).target c (Icc 0 1)→
      let b := fun t=>(extChartAt STModel p).symm (c t).1
      b 0∈H.outside→
      ∃ C D : ℝ,0≤C ∧ 0≤D ∧
      ∀ t∈Icc (0:ℝ) 1,MapsTo b (Icc 0 t) H.outside→
        (∀ s∈Icc 0 t,∃ d,HasDerivAt (clock ∘ b) d s ∧ |d|≤C) ∧
        ContinuousOn (radial ∘ b) (Icc 0 t) ∧
        ∀ s∈Ioo 0 t,R<radial (b s)→∃ d,HasDerivAt (radial ∘ b) d s ∧ |d|≤D) :
    False := by
  let _ : T2Space M := H.hausdorff
  obtain ⟨p,hp⟩ := H.horizon_nonempty
  change p∈closure H.outside ∧ p∉interior H.outside at hp
  let e := restMassActualOriginalAmbientOpenChart p
  have M0 : p∈e.source := mem_extChartAt_source p
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target e.open_target
    (Subset.rfl) (e p) (e.map_source M0)
  have H0 := rest_mass_actual_normal_box_no_first_boundary_from_proper_speeds H.outside
    H.actualOutside_isOpen p hp.1 e M0 (coordTensor H.g p) A clock radial R proper (speed p)
  have O : IsOpen H.outside := H.actualOutside_isOpen
  exact hp.2 (O.interior_eq.symm ▸ H0)

#print axioms restMassActualOriginalAmbientOpenChart
#print axioms rest_mass_actual_original_horizon_excludes_proper_speed_envelope
end
end EMClassification.Tod3.RestHarmonic
