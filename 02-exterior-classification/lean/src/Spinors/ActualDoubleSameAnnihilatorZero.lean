import integration_tod3.SpinActualOpenHalfCompactAmplitude
import integration_tod3.SpinActualOpenHalfAmplitudePropagation
import integration_tod3.SpinActualOneSidedWeightedRays
import integration_tod3.SpinActualMarkedWeightedDiracDensity

/-! Both halves of the actual double use the same weighted
annihilator and compact cutoffs, but their matter coefficients
are local. Swapping the order in the paired integrated scalar
book pays the second half; no derivative there is computed
through a reflected Maxwell field across the seam. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SpinWeak PairedGeometry
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10800000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_double_same_two_half_transport_limits_force_annihilator_zero
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (W : Bool→Set M) (Wo : ∀ k,IsOpen (W k)) (Wp : ∀ k,IsPreconnected (W k))
    (cover : closure (W false∪W true)=univ)
    (E : Bool→M→SpaceModel→Tangent)
    (EC : ∀ k p i,ContinuousOn (fun y=>E k p y i) (A.halfWrittenTarget (W k) p))
    (C : ∀ k,ActualMarkedOneSidedRays (A:=A) D (W k) (E k) Y μ)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (ψs : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (ξL : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight))
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (r : Bool→ℕ→M→ℝ)
    (rI : ∀ k n,IntegrableOn (r k n) (W k) A.volume)
    (rL : ∀ k,Tendsto (fun n=>∫ x in W k,r k n x ∂A.volume) atTop (𝓝 0))
    (rread :
      let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
      let τ := D.markedRegularizer
      let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
      ∀ k n p y,y∈A.halfWrittenTarget (W k) p→ 
        r k n ((A.chart p).symm y)=
          sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (v n ∘ (A.chart p).symm) y-
            v n ((A.chart p).symm y) • E k p y)) :
    ξ=F.realZero := by
  let X := fun x=>F.squaredNorm (ξ x)
  have XC : Continuous X := F.physical_squaredNorm_continuous_from_native_tests ξ
    (fun p i=>(ξs p i).continuousOn)
  have Xn : ∀ x,0≤X x := fun x=>F.actual_marked_squaredNorm_nonnegative (ξ x)
  have XS := F.actual_marked_norm_smooth_square ξ ξs
  have each (k : Bool) : ∀ x∈W k,X x=0 := by
    have H := D.actual_true_half_only_compact_tests_force_same_amplitude F (W k) (Wo k) ξ ξs ψs
      inverse (E k) (EC k) sym pos (r k) (rI k) (rL k) (rread k)
    obtain ⟨a,Z⟩ := (C k).actual_original_double_norm_zero_on_one_true_half_ray μ F B ξ ξs ξL sym pos H
    let w := (C k).map (a,(C k).s₀)
    have wm : w∈W k := (C k).stays a _ (mem_Ici.mpr le_rfl)
    exact actual_physical_smooth_square_amplitude_zero_propagates_on_true_open A (W k) (Wo k) (Wp k)
      X XC Xn XS (E k) (EC k) sym pos H w wm Z
  have Z := actual_physical_double_zero_from_same_amplitude_on_both_open_halves _ _ cover X XC (each false) (each true)
  funext x
  let p : ActualC30RMarkedSpinLift.WrittenChart A x := ⟨x,A.memSource x⟩
  have H : sqSpin (F.read p (ξ x))=0 := (F.squaredNorm_same_true_frame p (ξ x)).symm.trans (Z x)
  have Q := actual_sqSpin_zero_forces_zero H
  calc
    ξ x=F.write p (F.read p (ξ x)) := (F.write_read_in_own_chart p (ξ x)).symm
    _=F.write p (F.read p (F.realZero x)) := by rw [Q,F.read_realZero]
    _=F.realZero x := F.write_read_in_own_chart p (F.realZero x)

#print axioms ActualSpinEndHeightCover.actual_double_same_two_half_transport_limits_force_annihilator_zero
end
end EMClassification.Tod3.SpinEnd