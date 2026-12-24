import integration_tod3.SpinActualMarkedAnnularEnergy
import integration_tod3.SpinActualMarkedCylindricalVolume
import integration_tod3.SpinActualMarkedRegularizationWeight

/-! L5035–46: a single original cylindrical coordinate exhausts
the physical manifold; every test is the actual χ_T² ξ and its
regularized Dirac source tends to zero. The weight is not replaced. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

def actualC30RSpinCutoffScale (n : ℕ) : ℝ := (n:ℝ)+3

theorem actual_c30r_spin_cutoffScale_escapes :
    Tendsto actualC30RSpinCutoffScale atTop atTop := by
  refine tendsto_atTop.mpr (fun b=>?_ )
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with n hn
  unfold actualC30RSpinCutoffScale
  linarith only [hn]

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [T2Space M] [LocallyCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualSpinEndHeightCover

def markedCutoff (D : ActualSpinEndHeightCover M I) (n : ℕ) : M→ℝ :=
  actualSpinSmoothTailCutoff (actualC30RSpinCutoffScale n) ∘ D.height

def markedRegularizer (D : ActualSpinEndHeightCover M I) (n : ℕ) (x : M) : ℝ :=
  (actualC30RSpinCutoffScale n)⁻¹*(D.markedWeight x:ℝ)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] [T2Space M] [LocallyCompactSpace M] in
theorem actual_markedRegularizer_positive (D : ActualSpinEndHeightCover M I) (n : ℕ) (x : M) :
    0<D.markedRegularizer n x := by
  have h : 0<actualC30RSpinCutoffScale n := by
    unfold actualC30RSpinCutoffScale
    positivity
  exact mul_pos (inv_pos.mpr h) (D.markedWeight_positive x)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] [T2Space M] [LocallyCompactSpace M] in
theorem actual_markedRegularizer_tends_to_zero (D : ActualSpinEndHeightCover M I) (x : M) :
    Tendsto (fun n=>D.markedRegularizer n x) atTop (𝓝 0) := by
  simpa only [markedRegularizer,zero_mul,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp actual_c30r_spin_cutoffScale_escapes).mul_const ((D.markedWeight x:ℝ))

theorem actual_wide_cutoff_annihilator_source_vanishes
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (b C : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal C)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ) (null : F.physicalDirac ξ=F.realZero)
    (L : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight)) :
    (∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ) ∧
      IsCompact (F.sectionSupport (F.actualSquaredCutoffTest (D.markedCutoff n) ξ)) ∧
      Integrable (F.markedRegularizedCutoffDiracEnergy (D.markedCutoff n) (D.markedRegularizer n) ξ) A.volume) ∧
    (∀ x,∀ᶠ n in atTop,D.markedCutoff n x=1) ∧
    Tendsto (fun n=>∫ x,F.markedRegularizedCutoffDiracEnergy
      (D.markedCutoff n) (D.markedRegularizer n) ξ x ∂A.volume) atTop (𝓝 0) := by
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  obtain ⟨V,V₀,vol⟩ := D.actual_unit_height_slabs_of_same_marked_ends A.volume C endVol
  obtain ⟨K,_,profile⟩ := actual_smoothTransition_deriv_uniform
  let T := actualC30RSpinCutoffScale
  let Fₙ := fun n=>F.markedRegularizedCutoffDiracEnergy (D.markedCutoff n) (D.markedRegularizer n) ξ
  let budget := ∫ x,(D.markedWeight x:ℝ)*(Real.sqrt (F.squaredNorm (ξ x)))^2 ∂A.volume
  have T₀ (n : ℕ) : 2<T n := by
    unfold T actualC30RSpinCutoffScale
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have cuts (n : ℕ) := D.actual_c30r_cutoff_support_and_gradient F inverse b K profile native (T n) (T₀ n)
  have price (n : ℕ) :
      Integrable (Fₙ n) A.volume ∧ 0≤(∫ x,Fₙ n x ∂A.volume) ∧
      (∫ x,Fₙ n x ∂A.volume)≤4*(K*b)^2*Real.sqrt ((9*(3*V)/T n)*budget) := by
    let W := D.height ⁻¹' Icc (T n) (2*T n)
    obtain ⟨fin,area⟩ := actual_integer_annulus_volume_of_uniform_closed_slabs A.volume D.height V V₀ vol
      (n+3) (by omega)
    have wf : A.volume W≠⊤ := by
      simpa only [W,T,actualC30RSpinCutoffScale,Nat.cast_add,Nat.cast_ofNat] using fin
    have wV : A.volume.real W≤(3*V)*T n := by
      simpa only [W,T,actualC30RSpinCutoffScale,Nat.cast_add,Nat.cast_ofNat] using area
    have wm : MeasurableSet W := D.height_smooth.continuous.measurable measurableSet_Icc
    have τC : Continuous (D.markedRegularizer n) :=
      continuous_const.mul (NNReal.continuous_coe.comp D.markedWeight_continuous)
    have wc (x : M) (_ : x∈W) : (D.markedWeight x:ℝ)=((1+D.height x)^2)⁻¹ := rfl
    have Lc := cuts n
    exact B.actualMarked_cutoff_annular_energy_from_same_weighted_null F smooth
      (D.markedCutoff n) (D.markedRegularizer n) Lc.1 Lc.2.1 τC
      (D.actual_markedRegularizer_positive n) ξ ξs null D.markedWeight D.markedWeight_continuous
      D.markedWeight_positive L W wm wf D.height (T n) (3*V) (K*b)
      (by linarith only [T₀ n]) (by positivity) wV (fun _ hx=>hx) wc Lc.2.2.2.2.2.1
      Lc.2.2.2.2.2.2
  have inv : Tendsto (fun n=>(T n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp actual_c30r_spin_cutoffScale_escapes
  have innerLim : Tendsto (fun n=>(9*(3*V)/T n)*budget) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using (inv.const_mul (9*(3*V))).mul_const budget
  have sqLim : Tendsto (fun n=>Real.sqrt ((9*(3*V)/T n)*budget)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp innerLim
  refine ⟨?_,?_,?_⟩
  · intro n
    obtain ⟨S,C⟩ := F.actual_squaredCutoffTest_smooth_compact (D.markedCutoff n) ξ (cuts n).1 (cuts n).2.1 ξs
    exact ⟨S,C,(price n).1⟩
  · intro x
    exact (actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop (D.height x)).mono
      (fun n h=>(cuts n).2.2.2.1 x h)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using sqLim.const_mul (4*(K*b)^2))
      (Eventually.of_forall (fun n=>(price n).2.1)) (Eventually.of_forall (fun n=>(price n).2.2))

#print axioms actual_wide_cutoff_annihilator_source_vanishes
end ActualSpinEndHeightCover
end
end EMClassification.Tod3.SpinEnd
