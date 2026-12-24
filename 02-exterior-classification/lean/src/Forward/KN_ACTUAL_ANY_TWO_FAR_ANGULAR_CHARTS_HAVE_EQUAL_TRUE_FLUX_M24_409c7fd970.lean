import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_ANGULAR_STOKES_ON_ANY_COMPACT_SPATIAL_ROOM_OF_THE_REAL_DOC_M22

/-! One genuine Stokes comparison, retaining both clocks, both spatial
registrations and the entire hole in the spacelike slice. Smoothness of
the registrations is only used right on the parametrized sphere. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue ChartCovariance StationaryRicci MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel
local notation "L" => actualSphereHomotopySpatialInclusion
local notation "π₃" => actualSingleCoulombSpatialProjection

def knActualEndReadSphere (r:ℝ) (T:SpaceModel→ℝ) (W:SpaceModel→SpaceModel) (z:E):E:=
  let x:=π₃ (actualRecoveryAngularCylinderMap r z)
  T x • eAxis 0+L (W x)

theorem kn_actual_end_sphere_reads_its_two_physical_angular_functions_at_any_parameter
    (r:ℝ) (T:SpaceModel→ℝ) (W:SpaceModel→SpaceModel) (θ φ s:ℝ):
    let x:=r • angularDirection θ φ
    knActualEndReadSphere r T W (actualAngularParameters θ φ s)=T x • eAxis 0+L (W x) := by
  dsimp only [knActualEndReadSphere]
  rw [(actual_recovery_registered_angular_cylinder_true_clock_and_space r θ φ s).2]

theorem kn_actual_end_sphere_is_globally_smooth_as_an_angular_parametrization
    (r:ℝ) (T:SpaceModel→ℝ) (W:SpaceModel→SpaceModel)
    (t:∀a b,ContDiffAt ℝ ∞ T (r • angularDirection a b))
    (w:∀a b,ContDiffAt ℝ ∞ W (r • angularDirection a b)):
    ContDiff ℝ ∞ (knActualEndReadSphere r T W) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let X:=π₃ ∘ actualRecoveryAngularCylinderMap r
  have sd:ContDiffAt ℝ ∞ X z:=((π₃).contDiff.comp (actual_recovery_angular_cylinder_smooth r)).contDiffAt
  have pos:X z=r • angularDirection (z 1) (z 2):=by
    change π₃ (z 3 • eAxis 0+L (0+r • angularDirection (z 1) (z 2)))=_
    rw [zero_add,map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]
  have ts:ContDiffAt ℝ ∞ T (X z):=pos.symm ▸ t _ _
  have ws:ContDiffAt ℝ ∞ W (X z):=pos.symm ▸ w _ _
  exact ((ts.comp z sd).smul contDiffAt_const).add ((L).contDiff.contDiffAt.comp z (ws.comp z sd))

def knActualEndReadFlux (r:ℝ) (T:SpaceModel→ℝ) (W:SpaceModel→SpaceModel) (B:Cov2):ℝ:=
  (4*Real.pi)⁻¹*(∫a in (0:ℝ)..Real.pi,∫b in (0:ℝ)..2*Real.pi,
    actualCoordinatePull (knActualEndReadSphere r T W) B (actualAngularParameters a b 0) 1 2)

theorem kn_actual_original_compact_clock_and_space_interpolation_preserves_normalized_end_flux
    (Ω K:Set SpaceModel) (o:IsOpen Ω) (ck:IsCompact K) (sub:K⊆Ω)
    (r:ℝ) (T₀ T₁:SpaceModel→ℝ) (W₀ W₁:SpaceModel→SpaceModel)
    (t₀:∀a b,ContDiffAt ℝ ∞ T₀ (r • angularDirection a b)) (t₁:∀a b,ContDiffAt ℝ ∞ T₁ (r • angularDirection a b))
    (w₀:∀a b,ContDiffAt ℝ ∞ W₀ (r • angularDirection a b)) (w₁:∀a b,ContDiffAt ℝ ∞ W₁ (r • angularDirection a b))
    (sw:∀a b (s:unitInterval),let x:=r • angularDirection a b
      W₀ x+(s:ℝ) • (W₁ x-W₀ x)∈K)
    (B:Cov2) (Bs:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (π₃ ⁻¹' Ω))
    (alt:∀z,π₃ z∈Ω→(B z).transpose= -B z)
    (closed:∀z,π₃ z∈Ω→∀i j k,exteriorDerivative B z i j k=0) :
    knActualEndReadFlux r T₁ W₁ B=knActualEndReadFlux r T₀ W₀ B := by
  let G:=fun z:E=>(T₀ (π₃ z)+z 0*(T₁ (π₃ z)-T₀ (π₃ z))) • eAxis 0+
    L (W₀ (π₃ z)+z 0 • (W₁ (π₃ z)-W₀ (π₃ z)))
  let C:=actualRecoveryAngularCylinderMap r
  let f:=G∘C
  have pos (z:E):π₃ (C z)=r • angularDirection (z 1) (z 2):=by
    change π₃ (z 3 • eAxis 0+L (0+r • angularDirection (z 1) (z 2)))=_
    rw [zero_add,map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]
  have gd (z:E):ContDiffAt ℝ ∞ G (C z):=by
    have td (T:SpaceModel→ℝ) (t:∀a b,ContDiffAt ℝ ∞ T (r • angularDirection a b)):
        ContDiffAt ℝ ∞ (T∘π₃) (C z):=(show ContDiffAt ℝ ∞ T (π₃ (C z)) by rw [pos];exact t _ _).comp _ (π₃).contDiff.contDiffAt
    have wd (W:SpaceModel→SpaceModel) (w:∀a b,ContDiffAt ℝ ∞ W (r • angularDirection a b)):
        ContDiffAt ℝ ∞ (W∘π₃) (C z):=(show ContDiffAt ℝ ∞ W (π₃ (C z)) by rw [pos];exact w _ _).comp _ (π₃).contDiff.contDiffAt
    have z0:ContDiffAt ℝ ∞ (fun y:E=>y 0) (C z):=(axisRead 0).contDiff.contDiffAt
    exact (((td _ t₀).add (z0.mul ((td _ t₁).sub (td _ t₀)))).smul contDiffAt_const).add
      ((L).contDiff.contDiffAt.comp _ ((wd _ w₀).add (z0.smul ((wd _ w₁).sub (wd _ w₀)))))
  have fs:ContDiff ℝ ∞ f:=contDiff_iff_contDiffAt.mpr fun z=>(gd z).comp z (actual_recovery_angular_cylinder_smooth r).contDiffAt
  have eval₀ (a b s:ℝ) : let x:=r • angularDirection a b
      f (actualAngularParameters a b s)=(T₀ x+s*(T₁ x-T₀ x)) • eAxis 0+L (W₀ x+s • (W₁ x-W₀ x)):=by
    dsimp only [f,Function.comp_apply,G,C]
    obtain ⟨q,v⟩:=actual_recovery_registered_angular_cylinder_true_clock_and_space r a b s
    rw [q,v]
  have track (a b:ℝ) (s:unitInterval):π₃ (f (actualAngularParameters a b s))∈K:=by
    rw [eval₀,map_add,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]
    exact sw a b s
  have st:=kn_actual_original_clock_sphere_worldtube_in_any_open_native_exterior_preserves_its_physical_flux Ω K o ck sub r G gd track B Bs alt closed
  let H₁:=knActualEndReadSphere r T₁ W₁
  let H₀:=knActualEndReadSphere r T₀ W₀
  have end₁ (a b:ℝ):H₁ (actualAngularParameters a b 0)=f (actualAngularParameters a b 1):=by
    rw [eval₀,show H₁=knActualEndReadSphere r T₁ W₁ from rfl,kn_actual_end_sphere_reads_its_two_physical_angular_functions_at_any_parameter]
    simp
  have end₀ (a b:ℝ):f (actualAngularParameters a b 0)=H₀ (actualAngularParameters a b 0):=by
    rw [eval₀,show H₀=knActualEndReadSphere r T₀ W₀ from rfl,kn_actual_end_sphere_reads_its_two_physical_angular_functions_at_any_parameter]
    simp
  apply congrArg (fun x:ℝ=>(4*Real.pi)⁻¹*x)
  exact (actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B H₁ f
    (kn_actual_end_sphere_is_globally_smooth_as_an_angular_parametrization _ _ _ t₁ w₁) fs 0 1 end₁).trans
    (st.trans (actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B f H₀ fs
      (kn_actual_end_sphere_is_globally_smooth_as_an_angular_parametrization _ _ _ t₀ w₀) 0 0 end₀))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_end_sphere_is_globally_smooth_as_an_angular_parametrization
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_compact_clock_and_space_interpolation_preserves_normalized_end_flux
