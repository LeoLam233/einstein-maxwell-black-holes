import TOD2_FORWARD_KN_ACTUAL_ANY_GENUINE_KN_MATCH_ALONE_PRODUCES_TRUE_SIGNED_FIELDS_AND_ITS_ORTHOGONALLY_MARKED_RAW_SPHERES_M24
import TOD2_FORWARD_KN_ACTUAL_BOTH_FULL_DYONIC_PENCILS_ARE_CLOSED_ON_THE_SAME_NATIVE_DOC_OF_AN_ARBITRARY_TRUE_MATCH_M22
import TOD2_FORWARD_KN_ACTUAL_ONE_NATIVE_SIGNED_FIELD_ON_THE_ROTATED_END_HAS_ITS_EXACT_STANDARD_POLAR_CHARGE_M25
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_RAW_AND_SIGNED_SPHERES_HAVE_IDENTICAL_FIELD_FLUX_ON_ALL_LARGE_RADII_M25
import TOD2_FORWARD_MP_ACTUAL_ORIGINAL_END_CUT_READS_ANY_SMOOTH_ANGULAR_MAP_M11

/-! From just an original KN g/T/F identification obtain a single
constant end handedness and both original, signed, exactly constant
large-radius fluxes of one physical Maxwell/Hodge pair. -/
namespace EMClassification.KNParameters
open Set Filter Function Metric KNConverse ConverseGlue MPCenters Tod3.Recovery Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
local notation "E" => SpaceTimeModel
local notation "π₃" => actualSingleCoulombSpatialProjection
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_one_genuine_match_fixes_a_common_signed_read_of_its_two_physical_fields_on_all_original_end_spheres
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    ∃ (e:ℝ) (B:MetricField M),(e=1∨e= -1) ∧ ActualDualOn H.outside H.g H.F B ∧
      ∃ R≥H.R,∀r>R,coordinateSphereFlux B H.selectedEnd.ι r=e*(p.electric*Real.cos θ) ∧
        coordinateSphereFlux H.F H.selectedEnd.ι r=e*(p.electric*Real.sin θ) := by
  let P:=p.toPhysicalConverse
  let U:=knActualShiftedFourCartesianOpen P
  let q:=p.electric*Real.cos θ
  let s:=p.electric*Real.sin θ
  let d:=outer P-P.M
  obtain ⟨F,B,A,T,W,R,rH,R₀,dual,read,reg,sweep⟩:=p.kn_actual_one_unmarked_physical_KN_match_fixes_all_raw_angular_fields_and_one_protected_orthogonal_sweep H α θ m
  obtain ⟨a,b,c,ha,hb,hc,dn,κ,kp,sl⟩:=kn_actual_orthogonal_end_frame_can_be_joined_to_a_signed_diagonal_with_uniform_radial_price A
  let D:=actualNativeCoframeVector (knActualThreeCartesianSigns a b c)
  let S₁:=max R (max d (d/κ))
  have e:a*b*c=1∨a*b*c= -1:=by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num
  refine ⟨a*b*c,B,e,dual,S₁,rH.trans (le_max_left _ _),?_⟩
  intro r hr
  have rR:R<r:=(le_max_left _ _).trans_lt hr
  have r0:0<r:=R₀.trans rR
  have rd:d<r:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr
  have rk:d/κ<r:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr
  have rr (a b:ℝ):‖r • angularDirection a b‖=r:=by rw [norm_smul,Real.norm_of_nonneg r0.le,original_actual_angular_direction_is_unit,mul_one]
  have t (a b:ℝ):ContDiffAt ℝ ∞ T (r • angularDirection a b):=(reg _ ((rr a b).symm ▸ rR)).2.1
  have w (a b:ℝ):ContDiffAt ℝ ∞ W (r • angularDirection a b):=(reg _ ((rr a b).symm ▸ rR)).2.2
  let f:=knActualEndReadSphere r T W
  have fs:ContDiff ℝ ∞ f:=kn_actual_end_sphere_is_globally_smooth_as_an_angular_parametrization r T W t w
  let Ω:Set SpaceModel:={x|d<‖x‖}
  have src:π₃ ⁻¹' Ω=(U:Set E):=by
    ext z
    change d<‖π₃ z‖ ↔ d<‖knActualCartesianSpatialCL z‖
    have sp:knActualCartesianSpatialCL z=π₃ z:=(kn_actual_shifted_Cartesian_spatial_projection_is_published z).trans (by ext i;rfl)
    rw [sp]
  have outside (a b:ℝ):H.selectedEnd.ι (r • angularDirection a b)∈H.outside:=by
    let j:H.FarLabel:=⟨r • angularDirection a b,(rr a b).symm ▸ rH.trans_lt rR⟩
    change H.selectedEnd.ι j.val∈H.outside
    rw [←H.actualTailCut_val j]
    exact (H.actualTailCut j).val.property
  have location (a b:ℝ):F.toFun (H.selectedEnd.ι (r • angularDirection a b))=f (actualAngularParameters a b 0):=
    ((reg _ ((rr a b).symm ▸ rR)).1).trans (kn_actual_end_sphere_reads_its_two_physical_angular_functions_at_any_parameter r T W a b 0).symm
  have ins (a b:ℝ):f (actualAngularParameters a b 0)∈U:=(location a b) ▸ F.mapsTo (outside a b)
  have mark (a b:ℝ):H.selectedEnd.ι (r • angularDirection a b)=F.invFun (f (actualAngularParameters a b 0)):=by
    rw [←location,F.left_inv (outside a b)]
  have measure (G:MetricField M) (e₁ e₂:ℝ)
      (coeff:e₁=q∧e₂=s∨e₁= -s∧e₂=q)
      (j:∀z:U,∀v w:E,let J:=mfderiv STModel STModel F.invFun z.val
        G (F.invFun z.val) (J v) (J w)=chartB (knActualCartesianWrittenFaraday P e₁ e₂) z.val v w):
      coordinateSphereFlux G H.selectedEnd.ι r=(a*b*c)*e₂:=by
    let N:=knActualCartesianWrittenFaraday P e₁ e₂
    have cval:N=knActualCartesianWrittenFaraday P q s∨N=knActualCartesianWrittenFaraday P (-s) q:=by
      rcases coeff with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨ns,na,nc⟩:=kn_actual_both_physical_dyonic_pencils_of_one_true_inverse_match_are_smooth_alternating_closed
      H P q s F (fun z v w=>⟨(read z v w).1,(read z v w).2.1⟩) N cval
    have raw:=mp_actual_original_nonconstant_clock_marking_reads_true_angular_integral (U:Set E) U.isOpen F.invFun F.inv_smooth
      G N (fun z hz=>j ⟨z,hz⟩) H.selectedEnd.ι r f fs 0 ins mark
    change coordinateSphereFlux G H.selectedEnd.ι r=knActualEndReadFlux r T W N at raw
    have move:=kn_actual_one_compact_orthogonal_then_original_clock_sweep_gives_exact_normalized_flux A D dn κ kp sl
      d r r0 rk T W t w (sweep r rR) N (fun i j=>src.symm ▸ ns i j) (fun z _=>na z)
      (fun z hz=>nc z (by change z∈(U:Set E);rw [←src];exact hz))
    exact raw.trans (move.trans (kn_actual_true_KN_cartesian_pencil_on_a_signed_round_model_sphere_returns_its_measured_oriented_charge
      P e₁ e₂ r r0 rd a b c ha hb hc dn))
  exact ⟨measure B (-s) q (Or.inr ⟨rfl,rfl⟩) (fun z v w=>(read z v w).2.2),
    measure H.F q s (Or.inl ⟨rfl,rfl⟩) (fun z v w=>(read z v w).2.1)⟩

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_one_genuine_match_fixes_a_common_signed_read_of_its_two_physical_fields_on_all_original_end_spheres
