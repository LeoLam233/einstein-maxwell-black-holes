import integration_tod3.SpinActualPhysicalHilbertOverlapContinuity
import integration_tod3.SpinActualMarkedGlobalRepresentative
import integration_tod3.SpinActualNormalizedPhysicalCore
import integration_tod3.RestActualMassPositiveAtlas

/-! One finite connected physical core receives the very same
strong limits in its actual unitary spin transition charts. The
output is an honest section of the existing physical fibres,
with a continuous nonnegative norm and strong physical L². -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness RestHarmonic
open scoped Topology ContDiff BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15200000

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem ActualC30RMarkedSpinLift.hilbert_written_norm_is_same_physical_amplitude
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x) {p x : M}
    (h : x∈(A.chart p).source) :
    ‖actualSpinHilbertOf (F.writtenSection ψ p (A.chart p x))‖=F.markedPhysicalSpinNorm ψ x := by
  rw [F.writtenSection_at_actual_point ψ h,markedPhysicalSpinNorm,
    F.squaredNorm_same_true_frame ⟨p,h⟩]
  change ‖actualSpinHilbertOf (F.read ⟨p,h⟩ (ψ x))‖=
    Real.sqrt (hRe (F.read ⟨p,h⟩ (ψ x)) (F.read ⟨p,h⟩ (ψ x)))
  rw [←actual_spin_real_hilbert_pair,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem ActualC30RMarkedSpinLift.actual_finite_native_strong_limits_glue_one_physical_section
    (F : ActualC30RMarkedSpinLift A) (p : I→M) (Ω : I→Set SpaceModel)
    (Oo : ∀ i,IsOpen (Ω i)) (sub : ∀ i,Ω i⊆(A.chart (p i)).target)
    (cover : ∀ x,∃ i,x∈A.physicalImage (p i) (Ω i))
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (z : I→SpaceModel→Spin) (zC : ∀ i j,ContDiffOn ℝ ∞ (fun y=>z i y j) (Ω i)) :
    let U := fun i=>A.physicalImage (p i) (Ω i)
    let r := fun n i (x : M)=>actualSpinHilbertOf (F.writtenSection (ψ n) (p i) (A.chart (p i) x))
    let q := fun i (x : M)=>actualSpinHilbertOf (z i (A.chart (p i) x))
    (∀ n i,IntegrableOn (fun x=>‖r n i x-q i x‖^2) (U i) A.volume) →
    (∀ i,Tendsto (fun n=>∫ x in U i,‖r n i x-q i x‖^2 ∂A.volume) atTop (𝓝 0)) →
    ∃ ξ : ∀ x,F.PhysicalFiber x,
      (∀ i y,y∈Ω i→F.writtenSection ξ (p i) y=z i y) ∧
      Continuous (F.markedPhysicalSpinNorm ξ) ∧
      (∀ n,Integrable (fun x=>(F.markedPhysicalSpinNorm (ψ n) x-F.markedPhysicalSpinNorm ξ x)^2) A.volume) ∧
      Tendsto (fun n=>∫ x,(F.markedPhysicalSpinNorm (ψ n) x-F.markedPhysicalSpinNorm ξ x)^2 ∂A.volume)
        atTop (𝓝 0) := by
  intro U r q IR QR
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  let T := fun i j x=>F.actualSpinHilbertChartChange (p j) (p i) x
  let a := fun n=>F.markedPhysicalSpinNorm (ψ n)
  let ζ := fun i x=>z i (A.chart (p i) x)
  have src (i : I) : U i⊆(A.chart (p i)).source := A.physicalImage_subset_source _ (sub i)
  have maps (i : I) : MapsTo (A.chart (p i)) (U i) (Ω i) := by
    rintro _ ⟨y,hy,rfl⟩
    rw [(A.chart (p i)).right_inv (sub i hy)]
    exact hy
  have Uo (i : I) : IsOpen (U i) := A.physicalImage_open _ (Oo i) (sub i)
  have ζC (i : I) : ContinuousOn (ζ i) (U i) :=
    (continuousOn_pi.mpr fun j=>(zC i j).continuousOn).comp
      ((A.chart (p i)).continuousOn.mono (src i)) (maps i)
  have qC (i : I) : ContinuousOn (q i) (U i) :=
    actual_spin_hilbert_read_continuous.comp_continuousOn (ζC i)
  have qT (i j : I) : ContinuousOn (fun x=>T i j x (q j x)) (U i∩U j) :=
    F.actual_physical_frame_transition_continuously_applies_to_read (p j) (p i) (ζ j) (U i∩U j)
      (fun _ h=>⟨src j h.2,src i h.1⟩) ((ζC j).mono inter_subset_right)
  have aC (n : ℕ) : Continuous (a n) :=
    Real.continuous_sqrt.comp
      (F.physical_squaredNorm_continuous_from_native_tests (ψ n) (fun p j=>(ψS n p j).continuousOn))
  have rd (n : ℕ) (i : I) (x : M) (hx : x∈U i) : a n x=‖r n i x‖ :=
    (F.hilbert_written_norm_is_same_physical_amplitude (ψ n) (src i hx)).symm
  have co (n : ℕ) (i j : I) (x : M) (hx : x∈U i∩U j) : r n i x=T i j x (r n j x) :=
    F.actual_marked_chart_hilbert_read_for_one_physical_section (p j) (p i) x (src j hx.2) (src i hx.1) (ψ n)
  obtain ⟨B,Bc,Br,agree,BI,BL⟩ := actual_common_spin_amplitude_strong_on_full_core
    U Uo cover T r q a aC rd co qC qT IR QR
  choose k kx using cover
  let ξ := fun x=>F.writeAt (p (k x)) x (ζ (k x) x)
  have own (x : M) : F.writtenSection ξ (p (k x)) (A.chart (p (k x)) x)=ζ (k x) x := by
    have h := src (k x) (kx x)
    rw [F.writtenSection_at_actual_point ξ h]
    change F.read ⟨p (k x),h⟩ (F.writeAt (p (k x)) x (ζ (k x) x))=_
    rw [F.writeAt_actual h]
    exact F.read_write_in_own_chart (⟨p (k x),h⟩ : WrittenChart A x) (ζ (k x) x)
  have read (i : I) (x : M) (xU : x∈U i) :
      F.writtenSection ξ (p i) (A.chart (p i) x)=ζ i x := by
    have C := F.actual_marked_chart_hilbert_read_for_one_physical_section (p (k x)) (p i) x
      (src (k x) (kx x)) (src i xU) ξ
    rw [own] at C
    apply Function.LeftInverse.injective actualSpinHilbertOf_left_inverse
    exact C.trans (agree i (k x) ⟨xU,kx x⟩).symm
  have eq : F.markedPhysicalSpinNorm ξ=B := by
    funext x
    have J := (F.hilbert_written_norm_is_same_physical_amplitude ξ (src (k x) (kx x))).symm
    rw [own] at J
    exact J.trans (Br (k x) x (kx x)).symm
  refine ⟨ξ,?_,eq.symm ▸ Bc,?_,?_⟩
  · intro i y hy
    let x := (A.chart (p i)).symm y
    have e : A.chart (p i) x=y := (A.chart (p i)).right_inv (sub i hy)
    have V := read i x ⟨y,hy,rfl⟩
    change F.writtenSection ξ (p i) (A.chart (p i) x)=z i (A.chart (p i) x) at V
    rwa [e] at V
  · rw [eq]
    exact BI
  · rw [eq]
    exact BL

#print axioms ActualC30RMarkedSpinLift.hilbert_written_norm_is_same_physical_amplitude
#print axioms ActualC30RMarkedSpinLift.actual_finite_native_strong_limits_glue_one_physical_section
end
end EMClassification.Tod3.SpinClifford
