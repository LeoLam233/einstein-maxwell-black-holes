import integration_tod3.SpinActualDoublePiecewiseSubtraction
import integration_tod3.SpinActualEveryEndHeightBoundary

/-! The piecewise scalar and smooth spin currents are first
subtracted on the same physical double. An original cylindrical
cutoff contracts the difference, allowing a successively smaller
end price without assuming global continuity through a seam. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_piecewise_double_physical_boundary_chain_on_same_height
    (j : M→SpaceModel) (J : RestActualSpatialDivergenceField A)
    (s : M→ℝ) (φ : ℝ→ℝ) (x : M) (d : ℝ)
    (ss : restActualSpatialWrittenSmooth A s) (D : HasDerivAt φ d (s x)) :
    actualDoubleCutoffSpinSwitchDifference j J (φ ∘ s) x=
      d*actualDoubleCutoffSpinSwitchDifference j J s x := by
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
  have L := (D'.comp_hasFDerivAt y hS.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ b) y (j x)-fderiv ℝ (φ ∘ b) y (J.vector x y)=
    d*(fderiv ℝ b y (j x)-fderiv ℝ b y (J.vector x y))
  rw [L]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

theorem actual_marked_double_piecewise_boundary_annulus_limit
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (j : M→SpaceModel) (J : RestActualSpatialDivergenceField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (piece : ∀ n,Integrable (actualDoubleSwitchedPairing (A:=A) j (D.markedCutoff n)) A.volume)
    (V : ℝ) (V₀ : 0≤V)
    (vol : ∀ k : ℕ,A.volume (D.height ⁻¹' Icc (k:ℝ) ((k:ℝ)+1))≤ENNReal.ofReal V)
    (outer : ∀ ε>0,∃ R : ℝ,∀ x,R≤D.height x→
      |actualDoubleCutoffSpinSwitchDifference j J D.height x|≤ε) :
    Tendsto (fun n=>∫ x,actualDoubleCutoffSpinSwitchDifference j J (D.markedCutoff n) x ∂A.volume)
      atTop (𝓝 0) := by
  obtain ⟨C,C₀,slope⟩ := actual_smoothTransition_deriv_uniform
  let T := actualC30RSpinCutoffScale
  let B (n : ℕ) := actualDoubleCutoffSpinSwitchDifference j J (D.markedCutoff n)
  have hs : restActualSpatialWrittenSmooth A D.height := compatible _ D.height_smooth
  have T1 (n : ℕ) : 1≤T n := by
    have N : 0≤(n:ℝ) := Nat.cast_nonneg n
    unfold T actualC30RSpinCutoffScale
    linarith only [N]
  have chain (n : ℕ) (x : M) :
      B n x=actualSpinTailCutoffSlope (T n) (D.height x)*actualDoubleCutoffSpinSwitchDifference j J D.height x :=
    actual_piecewise_double_physical_boundary_chain_on_same_height j J D.height _ x _ hs (actual_spin_tail_cutoff_slope _ _)
  have bound (n : ℕ) (b : ℝ) (bp : 0≤b)
      (br : ∀ x,T n≤D.height x→|actualDoubleCutoffSpinSwitchDifference j J D.height x|≤b) :
      |∫ x,B n x ∂A.volume|≤(3*V*C)*b := by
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
    have LE (x : M) (hx : x∈U) : |B n x|≤(C/T n)*b := by
      have c1 : |actualSpinTailCutoffSlope (T n) (D.height x)|≤C/T n := by
        unfold actualSpinTailCutoffSlope
        rw [abs_div,abs_neg,abs_of_pos P]
        exact (div_le_div_iff_of_pos_right P).mpr (slope _)
      rw [chain,abs_mul]
      exact mul_le_mul c1 (br x hx.1) (abs_nonneg _) (div_nonneg C₀ P.le)
    obtain ⟨Cs,Ck,_⟩ := D.actual_cutoffs_with_original_support (T n) (T1 n)
    have cs : restActualSpatialWrittenSmooth A (D.markedCutoff n) := compatible _ Cs
    have BI : Integrable (B n) A.volume :=
      (piece n).sub (actual_real_vector_test_integrable J _ cs Ck).2
    let : IsFiniteMeasure (A.volume.restrict U) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr finU⟩
    have q : Integrable (fun _ : M=>(C/T n)*b) (A.volume.restrict U) := integrable_const _
    have BN (x : M) (hx : x∈U) : ‖B n x‖≤(C/T n)*b := by
      simpa only [Real.norm_eq_abs] using LE x hx
    have N : ∫ x in U,‖B n x‖ ∂A.volume≤∫ x in U,(C/T n)*b ∂A.volume :=
      integral_mono_ae (BI.mono_measure Measure.restrict_le_self).norm q
        ((ae_restrict_mem Um).mono BN)
    have P0 : 0≤(C/T n)*b := mul_nonneg (div_nonneg C₀ P.le) bp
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
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(3*V*C+1)
  have M₀ : 0≤3*V*C := by positivity
  have δ₀ : 0<δ := div_pos hε (by positivity)
  obtain ⟨R,P⟩ := outer δ δ₀
  filter_upwards [actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop R] with n hn
  rw [Real.dist_eq,sub_zero]
  refine (bound n δ δ₀.le (fun x hx=>P x (hn.trans hx))).trans_lt ?_
  unfold δ
  rw [←mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<3*V*C+1)).mpr (by linarith only [hε])

theorem actual_double_piecewise_boundary_from_each_marked_end
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (j : M→SpaceModel) (J : RestActualSpatialDivergenceField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (piece : ∀ n,Integrable (actualDoubleSwitchedPairing (A:=A) j (D.markedCutoff n)) A.volume)
    (V : ℝ) (endVolume : ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (perEnd : ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
      |actualDoubleCutoffSpinSwitchDifference j J D.height x|≤ε) :
    Tendsto (fun n=>∫ x,actualDoubleCutoffSpinSwitchDifference j J (D.markedCutoff n) x ∂A.volume)
      atTop (𝓝 0) := by
  let : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  obtain ⟨V',V0,VB⟩ := D.actual_unit_height_slabs_of_same_marked_ends A.volume V endVolume
  exact actual_marked_double_piecewise_boundary_annulus_limit D j J compatible piece V' V0 VB
    (D.actual_same_endwise_tail_bound_at_height _ perEnd)

#print axioms actual_piecewise_double_physical_boundary_chain_on_same_height
#print axioms actual_marked_double_piecewise_boundary_annulus_limit
#print axioms actual_double_piecewise_boundary_from_each_marked_end
end
end EMClassification.Tod3.SpinEnd
