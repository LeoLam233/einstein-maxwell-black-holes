import integration_tod3.SpinActualFourSlotsStrongAmplitude
import integration_tod3.SpinActualNativeStrongReturnsPhysicalVolume
import integration_tod3.SpinActualRealToNativeParallelSpinor
import integration_tod3.SpinActualPhysicalHilbertOverlapContinuity

/-! Strong convergence in genuine full native scalar cells
returns to the identical physical spin norm and volume on a chart
window. Only an off-window measurable extension of the squared
difference is used, never an extension of the physical sequence. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness
open scoped Topology ContDiff BigOperators NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem actual_true_four_native_slots_strong_return_to_same_atlas_Hilbert
    (F : ActualC30RMarkedSpinLift A) (p : M) (Ω : Set SpaceModel)
    (Ωo : IsOpen Ω) (inside : Ω⊆(A.chart p).target)
    (D : ℝ) (Db : ∀ y∈Ω,actualHorizontalChartDensity (A.metric p) y≤D)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (z : SpaceModel→Spin) (zs : ∀ j,ContDiffOn ℝ ∞ (fun y=>z y j) Ω)
    (I : ∀ n i,IntegrableOn (fun y=>(readSpinRealSlot (F.writtenSection (ψ n) p y) i-
      readSpinRealSlot (z y) i)^2) Ω volume)
    (S : ∀ i,Tendsto (fun n=>∫ y in Ω,(readSpinRealSlot (F.writtenSection (ψ n) p y) i-
      readSpinRealSlot (z y) i)^2) atTop (𝓝 0)) :
    let U := A.physicalImage p Ω
    let u := fun n x=>actualSpinHilbertOf (F.writtenSection (ψ n) p (A.chart p x))
    let Z := fun x=>actualSpinHilbertOf (z (A.chart p x))
    (∀ n,IntegrableOn (fun x=>‖u n x-Z x‖^2) U A.volume) ∧
    Tendsto (fun n=>∫ x in U,‖u n x-Z x‖^2 ∂A.volume) atTop (𝓝 0) := by
  classical
  intro U u Z
  let e := A.chart p
  let b := fun (n : ℕ) (y : SpaceModel)=>
    ‖actualSpinHilbertOf (F.writtenSection (ψ n) p y)-actualSpinHilbertOf (z y)‖^2
  let v := fun n=>(b n) ∘ e
  have Uo : IsOpen U := A.physicalImage_open p Ωo inside
  have source : U⊆e.source := A.physicalImage_subset_source p inside
  have target : MapsTo e U Ω := by
    rintro _ ⟨y,hy,rfl⟩
    change e (e.symm y)∈Ω
    rw [e.right_inv (inside hy)]
    exact hy
  have zC : ContinuousOn z Ω := continuousOn_pi.mpr fun j=>(zs j).continuousOn
  have c (n : ℕ) : ContinuousOn (F.writtenSection (ψ n) p) Ω :=
    continuousOn_pi.mpr fun j=>((ψS n p j).continuousOn.mono inside)
  have vC (n : ℕ) : ContinuousOn (v n) U := by
    have C₀ := actual_spin_hilbert_read_continuous.comp_continuousOn (c n)
    have C₁ := actual_spin_hilbert_read_continuous.comp_continuousOn zC
    exact (((C₀.sub C₁).norm.pow 2).comp (e.continuousOn.mono source) target)
  obtain ⟨Bi,BL⟩ := actual_four_real_slots_strong_gives_same_spin_Hilbert_strong
    ((volume : Measure SpaceModel).restrict Ω) (fun n=>F.writtenSection (ψ n) p) z I S
  have transfer (n : ℕ) :
      IntegrableOn (v n) U A.volume ∧
      (∫ x in U,v n x ∂A.volume)≤D*(∫ y in Ω,b n y) := by
    let w := U.piecewise (v n) (fun _=>0)
    have wm : Measurable w :=
      (vC n).measurable_piecewise continuous_const.continuousOn Uo.measurableSet
    have W (x : M) (hx : x∈U) : w x=v n x := piecewise_eq_of_mem _ _ _ hx
    have wx : w=ᵐ[A.volume.restrict U] v n :=
      (ae_restrict_mem Uo.measurableSet).mono W
    have wc : (w ∘ e.symm)=ᵐ[(volume : Measure SpaceModel).restrict Ω] b n := by
      filter_upwards [ae_restrict_mem Ωo.measurableSet] with y hy
      change w (e.symm y)=b n y
      rw [W (e.symm y) ⟨y,hy,rfl⟩]
      change b n (e (e.symm y))=b n y
      rw [e.right_inv (inside hy)]
    have T := A.actual_compact_native_strong_price_pushes_to_true_volume p Ωo.measurableSet
      inside D Db w wm (fun x hx=>by rw [W x hx]; exact sq_nonneg _) ((Bi n).congr wc.symm)
    exact ⟨T.1.congr wx,by
      rw [←integral_congr_ae wx,←integral_congr_ae wc]
      exact T.2⟩
  refine ⟨fun n=>(transfer n).1,?_⟩
  have BL' : Tendsto (fun n=>D*(∫ y in Ω,b n y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using BL.const_mul D
  have v₀ (n : ℕ) : 0≤∫ x in U,v n x ∂A.volume := integral_nonneg fun _=>sq_nonneg _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds BL'
    (Eventually.of_forall v₀) (Eventually.of_forall fun n=>(transfer n).2)

#print axioms actual_true_four_native_slots_strong_return_to_same_atlas_Hilbert
end
end EMClassification.Tod3.SpinClifford
