import integration_tod3.SpinActualSamePhysicalCutoffBook
import integration_tod3.SpinActualMarkedVanishingCutoff

/-! The actual wide cylindrical height cutoff is used as the
test in the paired book. Its derivative multiplies the *difference*
of the physical longitudinal currents, before any estimate on
their separate growing terms. One power of T cancels the true
volume O(T) of the same marked annuli. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_paired_physical_boundary_chain_on_same_height
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (s : M→ℝ) (φ : ℝ→ℝ) (x : M) (d : ℝ)
    (ss : restActualSpatialWrittenSmooth A s) (D : HasDerivAt φ d (s x)) :
    actualPhysicalPairedCutoffBoundary W J K (φ ∘ s) x=
      d*actualPhysicalPairedCutoffBoundary W J K s x := by
  let e := A.chart x
  let y := e x
  let b := s ∘ e.symm
  have px := A.memSource x
  have yt := e.map_source px
  have hS : DifferentiableAt ℝ b y :=
    ((ss x y yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have R : b y=s x := by
    change s (e.symm (e x))=s x
    rw [e.left_inv px]
  have D' : HasDerivAt φ d (b y) := R.symm ▸ D
  have clm := (D'.comp_hasFDerivAt y hS.hasFDerivAt).fderiv
  have j (L : RestActualSpatialDivergenceField A) : L.pairing (φ ∘ s) x=d*L.pairing s x := by
    change fderiv ℝ (φ ∘ b) y (L.vector x y)=d*(fderiv ℝ b y (L.vector x y))
    rw [clm]
    rfl
  have k (i : Ix3) : normCutSpatialPartial (φ ∘ b) y i=d*normCutSpatialPartial b y i := by
    unfold normCutSpatialPartial
    rw [clm]
    rfl
  have w : W.cutoffDerivativePairing (φ ∘ s) x=d*W.cutoffDerivativePairing s x := by
    let V := actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x) y
    change dot (normCutSpatialPartial (φ ∘ b) y) V=d*dot (normCutSpatialPartial b y) V
    simp only [dot,k]
    ring
  unfold actualPhysicalPairedCutoffBoundary
  rw [j J,j K,w]
  ring

theorem actual_marked_paired_boundary_annulus_limit
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (V : ℝ) (V₀ : 0≤V)
    (vol : ∀ k : ℕ,A.volume (D.height ⁻¹' Icc (k:ℝ) ((k:ℝ)+1))≤ENNReal.ofReal V)
    (b : ℕ→ℝ) (bp : ∀ n,0≤b n) (lim : Tendsto b atTop (𝓝 0))
    (outer : ∀ n x,x∈D.height ⁻¹' Icc (actualC30RSpinCutoffScale n) (2*actualC30RSpinCutoffScale n) →
      |actualPhysicalPairedCutoffBoundary W J K D.height x|≤b n) :
    Tendsto (fun n=>∫ x,actualPhysicalPairedCutoffBoundary W J K (D.markedCutoff n) x ∂A.volume)
      atTop (𝓝 0) := by
  obtain ⟨C,C₀,slope⟩ := actual_smoothTransition_deriv_uniform
  let T := actualC30RSpinCutoffScale
  let B (n : ℕ) := actualPhysicalPairedCutoffBoundary W J K (D.markedCutoff n)
  have hs : restActualSpatialWrittenSmooth A D.height := compatible _ D.height_smooth
  have T1 (n : ℕ) : 1≤T n := by
    have N : 0≤(n:ℝ) := Nat.cast_nonneg n
    unfold T actualC30RSpinCutoffScale
    linarith only [N]
  have chain (n : ℕ) (x : M) :
      B n x=actualSpinTailCutoffSlope (T n) (D.height x)*actualPhysicalPairedCutoffBoundary W J K D.height x :=
    actual_paired_physical_boundary_chain_on_same_height W J K D.height _ x _ hs (actual_spin_tail_cutoff_slope _ _)
  have bound (n : ℕ) : |∫ x,B n x ∂A.volume|≤(3*V*C)*b n := by
    let U := D.height ⁻¹' Icc (T n) (2*T n)
    have Um : MeasurableSet U := D.height_smooth.continuous.measurable measurableSet_Icc
    obtain ⟨fin,area⟩ := actual_integer_annulus_volume_of_uniform_closed_slabs
      A.volume D.height V V₀ vol (n+3) (by omega)
    have finU : A.volume U≠⊤ := by
      simpa only [U,T,actualC30RSpinCutoffScale,Nat.cast_add,Nat.cast_ofNat] using fin
    have areaU : A.volume.real U≤(3*V)*T n := by
      simpa only [U,T,actualC30RSpinCutoffScale,Nat.cast_add,Nat.cast_ofNat] using area
    have P : 0<T n := zero_lt_one.trans_le (T1 n)
    have O (x : M) (hx : x∉U) : B n x=0 := by
      have off : D.height x<T n ∨ 2*T n<D.height x := by
        by_contra! q
        exact hx ⟨q.1,q.2⟩
      rw [chain,actual_spin_tail_cutoff_slope_has_exact_support _ _ P off,zero_mul]
    have LE (x : M) (hx : x∈U) : |B n x|≤(C/T n)*b n := by
      have c1 : |actualSpinTailCutoffSlope (T n) (D.height x)|≤C/T n := by
        unfold actualSpinTailCutoffSlope
        rw [abs_div,abs_neg,abs_of_pos P]
        exact (div_le_div_iff_of_pos_right P).mpr (slope _)
      rw [chain,abs_mul]
      exact mul_le_mul c1 (outer n x hx) (abs_nonneg _) (div_nonneg C₀ P.le)
    obtain ⟨Cs,Ck,_⟩ := D.actual_cutoffs_with_original_support (T n) (T1 n)
    have cs : restActualSpatialWrittenSmooth A (D.markedCutoff n) := compatible _ Cs
    have BI : Integrable (B n) A.volume :=
      (W.actual_cutoffDerivativePairing_integrable _ cs Ck).sub
        ((actual_real_vector_test_integrable J _ cs Ck).2.add (actual_real_vector_test_integrable K _ cs Ck).2)
    let : IsFiniteMeasure (A.volume.restrict U) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr finU⟩
    have q : Integrable (fun _ : M=>(C/T n)*b n) (A.volume.restrict U) := integrable_const _
    have BN (x : M) (hx : x∈U) : ‖B n x‖≤(C/T n)*b n := by
      simpa only [Real.norm_eq_abs] using LE x hx
    have N : ∫ x in U,‖B n x‖ ∂A.volume≤∫ x in U,(C/T n)*b n ∂A.volume :=
      integral_mono_ae (BI.mono_measure Measure.restrict_le_self).norm q
        ((ae_restrict_mem Um).mono BN)
    have P0 : 0≤(C/T n)*b n := mul_nonneg (div_nonneg C₀ P.le) (bp n)
    calc
      _ = |∫ x in U,B n x ∂A.volume| := by
        rw [setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ O)]
      _ ≤ ∫ x in U,‖B n x‖ ∂A.volume := by
        rw [←Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ _ := N.trans (by
        rw [setIntegral_const,smul_eq_mul]
        refine (mul_le_mul_of_nonneg_right areaU P0).trans ?_
        apply le_of_eq
        field_simp [P.ne'])
  have L : Tendsto (fun n=>(3*V*C)*b n) atTop (𝓝 0) := by simpa using lim.const_mul (3*V*C)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [L (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (bound n).trans_lt hn

#print axioms actual_paired_physical_boundary_chain_on_same_height
#print axioms actual_marked_paired_boundary_annulus_limit
end
end EMClassification.Tod3.SpinEnd