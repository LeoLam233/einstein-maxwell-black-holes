import TOD6_OTHER_END_ACTUAL_ON_THE_UNIFORM_ACTUAL_RADIAL_RATE_DISK_THE_INTRINSIC_LONGITUDINAL_TUBE_METRIC_HAS_ZERO_HORIZON_VALUE_AND_ITS_TRUE_FIRST_HEIGHT_JET_IS_MINUS_TWICE_THE_PHYSICAL_CLOCK_AND_ORIGINAL_NONAFFINITY_R5
import TOD6_OTHER_END_ACTUAL_THE_REAL_SPACETIME_METRIC_ON_THE_TUBES_OWN_MANIFOLD_LONGITUDINAL_VECTOR_HAS_ONE_UNIFORM_CLOSED_INTERVAL_QUADRATIC_REMAINDER_AFTER_ITS_OWN_FIRST_HEIGHT_DERIVATIVE_FOR_EVERY_COMPACT_INPUT_MARK
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.OwnsC30RIntrinsicQuadraticGSS
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (f:P→ℝ):Prop :=
  ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ y:P,∀ a:ℝ×ℝ,‖a‖≤R →
    let B:=H.originalMarkedOrbitDisk (γ y) (E y) a
    let k:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
    let g:=H.g (B 0) (H.timeDirection (B 0))
    let α:=g (velocity B 0)/g k
    let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
    let G:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Ψ (r,(a,0))
    G 0=0 ∧ HasDerivAt G (-2*α*f y) 0 ∧ ∀ r∈Icc (0:ℝ) R,|G r+2*α*f y*r|≤C*r^2

theorem ClassificationInput.other_end_actual_coherent_uniform_physical_first_jet_and_true_intrinsic_radial_hessian_pay_the_quadratic_C30R_metric_price_on_one_closed_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hγ:∀ y:P,Continuous (γ y)) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (f:P→ℝ)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0)
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ y:P,∀ j:M,∀ s:ℝ,γ y s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ y) L (E y) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hJ:H.OwnsIntrinsicOriginalInitialHeightJet γ L W E f):
    H.OwnsC30RIntrinsicQuadraticGSS γ L W E f:=by
  classical
  rcases isEmpty_or_nonempty P with hE | hN
  · let _ : IsEmpty P:=hE
    exact ⟨1,0,zero_lt_one,le_rfl,fun y => isEmptyElim y⟩
  let _ : Nonempty P:=hN
  obtain ⟨μ,hμ,hSlope⟩:=hJ
  obtain ⟨ρ,C,hρ,hC,hTaylor⟩:=H.other_end_actual_intrinsic_GSS_on_the_very_same_manifold_derivative_has_uniform_quadratic_error_with_its_true_first_height_derivative_on_a_closed_disk
    γ hγ hb L W E hW hSc hPair hSt hDyn
  let R:=min μ ρ/2
  have hM:0<min μ ρ:=lt_min hμ hρ
  have hR:0<R:=half_pos hM
  have hr:R<min μ ρ:=half_lt_self hM
  refine ⟨R,C,hR,hC,?_⟩
  intro y a ha
  let B:=H.originalMarkedOrbitDisk (γ y) (E y) a
  let k:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
  let g:=H.g (B 0) (H.timeDirection (B 0))
  let α:=g (velocity B 0)/g k
  let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let G:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Ψ (r,(a,0))
  have hS:G 0=0 ∧ HasDerivAt G (-2*α*f y) 0:=hSlope y a (ha.trans_lt (hr.trans_le (min_le_left _ _)))
  have hT:HasDerivAt G (deriv G 0) 0 ∧ ∀ r∈Icc (0:ℝ) ρ,|G r-G 0-deriv G 0*r|≤C*r^2:=
    hTaylor y a (ha.trans_lt (hr.trans_le (min_le_right _ _)))
  refine ⟨hS.1,hS.2,?_⟩
  intro r h
  have he:G r+2*α*f y*r=G r-G 0-deriv G 0*r:=by rw [hS.1,hS.2.deriv];ring
  rw [he]
  exact hT.2 r ⟨h.1,h.2.trans (hr.trans_le (min_le_right _ _)).le⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_coherent_uniform_physical_first_jet_and_true_intrinsic_radial_hessian_pay_the_quadratic_C30R_metric_price_on_one_closed_disk
