import integration_tod3.RestActualAtlasLapseCaccioppoliPair
import integration_tod3.RestActualSpatialGlobalCompactStokes
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem kn_actual_pairing_one_genuine_physical_divergence_field_with_the_true_differential_of_a_bounded_below_harmonic_height_reciprocal_cutoff_test
    {Y:Type*} [TopologicalSpace Y] (A:ActualSpatialMetricAtlas Y) (W:RestActualSpatialDivergenceField A)
    (w χ:Y→ℝ) (ws:restActualSpatialWrittenSmooth A w) (cs:restActualSpatialWrittenSmooth A χ)
    (wp:∀x,0<w x) (x:Y):
    W.pairing (fun y=>χ y*χ y/w y) x =
      2*(χ x/w x)*W.pairing χ x - (χ x/w x)^2*W.pairing w x:=by
  let test:Y→ℝ:=fun y=>χ y*χ y/w y
  have testS:restActualSpatialWrittenSmooth A test:=by
    intro p
    exact ((cs p).mul (cs p)).div (ws p) (fun y _=>(wp ((A.chart p).symm y)).ne')
  have pw:(fun y=>test y*w y)=(fun y=>χ y*χ y):=by
    funext y
    exact div_mul_cancel₀ _ (wp y).ne'
  let e:=A.chart x
  let z:=e x
  have zT:=e.map_source (A.memSource x)
  have df:=(((testS x) z zT).contDiffAt (e.open_target.mem_nhds zT)).differentiableAt (by simp)
  have dw:=(((ws x) z zT).contDiffAt (e.open_target.mem_nhds zT)).differentiableAt (by simp)
  have jp : W.pairing (fun y=>test y*w y) x =
      test x*W.pairing w x+w x*W.pairing test x:=by
    change fderiv ℝ ((test ∘ (A.chart x).symm)*(w ∘ (A.chart x).symm)) z (W.vector x z)=_
    rw [(df.hasFDerivAt.mul dw.hasFDerivAt).fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Function.comp_apply]
    change test (e.symm (e x))*W.pairing w x + w (e.symm (e x))*W.pairing test x=_
    rw [e.left_inv (A.memSource x)]
  rw [pw,W.pairing_square_actual_written χ cs x] at jp
  change W.pairing test x=_
  have pp : test x=χ x*χ x/w x:=rfl
  rw [pp] at jp
  field_simp [(wp x).ne'] at jp ⊢
  nlinarith only [jp]

theorem kn_actual_the_genuine_global_native_divergence_zero_test_with_one_physical_compact_square_over_its_positive_harmonic_height_gives_the_weighted_ground_state_identity
    {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [T2Space Y]
    [SecondCountableTopology Y] [NormalSpace Y] [SigmaCompactSpace Y] [LocallyCompactSpace Y]
    [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A:ActualSpatialMetricAtlas Y) (W:RestActualSpatialDivergenceField A)
    (compatible:∀φ:Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (w χ:Y→ℝ) (ws:restActualSpatialWrittenSmooth A w) (cs:restActualSpatialWrittenSmooth A χ)
    (wp:∀x,0<w x) (ck:HasCompactSupport χ) (hd:∀x,W.divergence x=0):
    (∫ x,2*(χ x/w x)*W.pairing χ x - (χ x/w x)^2*W.pairing w x ∂A.volume)=0:=by
  let test:Y→ℝ:=fun y=>χ y*χ y/w y
  have testS:restActualSpatialWrittenSmooth A test:=by
    intro p
    exact ((cs p).mul (cs p)).div (ws p) (fun y _=>(wp ((A.chart p).symm y)).ne')
  have tc:HasCompactSupport test:=by
    apply ck.of_isClosed_subset (isClosed_tsupport test)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (by simp [test,image_eq_zero_of_notMem_tsupport h])
  have st:=W.native_global_compact_test compatible test testS tc
  simpa only [hd,mul_zero,zero_add,test,
    kn_actual_pairing_one_genuine_physical_divergence_field_with_the_true_differential_of_a_bounded_below_harmonic_height_reciprocal_cutoff_test A W w χ ws cs wp] using st
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_global_native_divergence_zero_test_with_one_physical_compact_square_over_its_positive_harmonic_height_gives_the_weighted_ground_state_identity
