import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_NULL_EXPONENTIAL_COLLAR_OF_ANY_SMOOTH_CLOCK_SHEET_HAS_THE_EXACT_WRITTEN_JACOBIAN_BASE_DIFFERENTIAL_PLUS_OUTWARD_RADIAL_COLUMN_AT_EVERY_ZERO_RADIUS_POINT_R2
import TOD6_OTHER_END_ACTUAL_POSITIVE_PHYSICAL_SCREEN_PAIRING_GIVES_A_SMOOTH_ANGULAR_INVERSE_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_true_exponential_of_the_normalized_outward_null_on_a_regular_original_clock_sheet_has_an_actual_four_dimensional_local_inverse_at_its_genuine_zero_radius_points
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b:E→M)(N:(y:E)→TVec (b y))(x:E)(c:M)
    (hc:b x∈(extChartAt STModel c).source)(bc:ContinuousAt b x)
    (bs:ContDiffAt ℝ ∞ (fun y:E=>extChartAt STModel c (b y)) x)
    (ns:ContDiffAt ℝ ∞ (fun y:E=>chartForward c (b y) (N y)) x)
    (dim:Module.finrank ℝ (ℝ×E)=Module.finrank ℝ SpaceTimeModel) (k:SpaceTimeModel):
    let e:=extChartAt STModel c; let g:=chartB (coordTensor H.g c) (e (b x))
    let F:=fun z:ℝ×E=>e (H.actualExpBase (b z.2,z.1 • N z.2))
    let D:=fderiv ℝ (fun y:E=>e (b y)) x
    Injective D→(∀w:E,g k (D w)=0)→g k (chartForward c (b x) (N x))=1→
      ∃I:OpenPartialHomeomorph (ℝ×E) SpaceTimeModel,(0,x)∈I.source ∧ e (b x)∈I.target ∧
        (∀y,I y=F y) ∧ I.symm (e (b x))=(0,x) ∧ ContDiffAt ℝ ∞ I.symm (e (b x)) ∧
        (∀ᶠ y in 𝓝 ((0:ℝ),x),I.symm (F y)=y) ∧ ∀ᶠ w in 𝓝 (e (b x)),F (I.symm w)=w:=by
  intro e g F D di perp transverse
  obtain ⟨rest,regular,der⟩:=H.the_genuine_zero_radius_differential_of_the_physical_single_sheet_clock_collar_is_its_actual_sheet_differential_plus_the_same_normalized_outward_null_column b N x c hc bc bs ns
  have zero:F (0,x)=e (b x):=congrArg e rest
  let J:=fderiv ℝ F (0,x)
  have inj:Injective J:=by
    apply (injective_iff_map_eq_zero J.toLinearMap).mpr
    rintro ⟨r,w⟩ hw
    have proj:D w+r • chartForward c (b x) (N x)=0:=(der (r,w)).symm.trans hw
    have z:=congrArg (g k) proj
    change g k (D w+r • chartForward c (b x) (N x))=g k 0 at z
    rw [map_add,map_smul,smul_eq_mul,perp w,transverse,mul_one,zero_add,map_zero] at z
    have inker:D w=0:=by simpa only [z,zero_smul,add_zero] using proj
    exact Prod.ext z (di (inker.trans D.map_zero.symm))
  have onto:Surjective J:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) dim).mp inj
  let A:(ℝ×E)≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective J.toLinearMap ⟨inj,onto⟩).toContinuousLinearEquiv
  have eq:(A:(ℝ×E)→L[ℝ]SpaceTimeModel)=J:=ContinuousLinearMap.ext (fun _=>rfl)
  have cs:ContDiffAt ℝ ∞ F (0,x):=regular
  have d:HasFDerivAt F (A:(ℝ×E)→L[ℝ]SpaceTimeModel) (0,x):=eq.symm ▸ (cs.differentiableAt (by simp)).hasFDerivAt
  let I:=cs.toOpenPartialHomeomorph F d (by simp)
  have ix:(0,x)∈I.source:=cs.mem_toOpenPartialHomeomorph_source d (by simp)
  have iy:F (0,x)∈I.target:=cs.image_mem_toOpenPartialHomeomorph_target d (by simp)
  have smooth:ContDiffAt ℝ ∞ I.symm (F (0,x)):=cs.to_localInverse d (by simp)
  refine ⟨I,ix,zero ▸ iy,fun _=>rfl,zero ▸ I.left_inv ix,zero ▸ smooth,?_,?_⟩
  · filter_upwards [I.open_source.mem_nhds ix] with y hy;exact I.left_inv hy
  · filter_upwards [I.open_target.mem_nhds (zero ▸ iy)] with w hw;exact I.right_inv hw
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_exponential_of_the_normalized_outward_null_on_a_regular_original_clock_sheet_has_an_actual_four_dimensional_local_inverse_at_its_genuine_zero_radius_points
