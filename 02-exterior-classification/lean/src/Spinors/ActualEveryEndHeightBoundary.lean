import integration_tod3.SpinActualPairedHeightBoundaryLimit

/-! Genuine annular uniform bounds are produced from the physical
endwise flux differences by a finite-end cutoff. No independent
sequence of small boundary books, nor a changed longitudinal
height, is introduced. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_same_endwise_tail_bound_at_height
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    (D : ActualSpinEndHeightCover M I) (f : M→ℝ)
    (perEnd : ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→|f x|≤ε) :
    ∀ ε : ℝ,0<ε→∃ R : ℝ,∀ x,R≤D.height x→|f x|≤ε := by
  classical
  intro ε εp
  choose R H using fun i=>perEnd i ε εp
  let m := ∑ i,|R i|
  have m0 : 0≤m := Finset.sum_nonneg (fun i _=>abs_nonneg (R i))
  refine ⟨3+m,fun x hx=>?_⟩
  have g : ¬ D.height x≤2 := by linarith only [hx,m0]
  have p : x∉{y : M | D.height y≤2} := g
  rw [D.height_actual_sublevel 2 (by norm_num)] at p
  have P : x∈⋃ i,{y | y∈D.tail i ∧ 2<D.depth i y} := by simpa only [mem_compl_iff,not_not] using p
  obtain ⟨i,hi⟩ := mem_iUnion.mp P
  have D0 : D.height x=D.depth i x := by
    rw [D.height_on_end i hi.1,actual_spin_depth_profile_far _ hi.2.le]
  have ri : R i≤m := (le_abs_self _).trans (Finset.single_le_sum
    (f:=fun j=>|R j|) (fun j _=>abs_nonneg (R j)) (Finset.mem_univ i))
  exact H i x hi.1 (D0 ▸ (ri.trans (by linarith only [hx])))

theorem ActualSpinEndHeightCover.actual_tail_annular_bound_from_each_real_end
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    (D : ActualSpinEndHeightCover M I) (f : M→ℝ) (fc : Continuous f)
    (perEnd : ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→|f x|≤ε) :
    ∃ b : ℕ→ℝ,(∀ n,0≤b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ n x,x∈D.height ⁻¹' Icc (actualC30RSpinCutoffScale n) (2*actualC30RSpinCutoffScale n)→
        |f x|≤b n := by
  let T := actualC30RSpinCutoffScale
  let U (n : ℕ) := D.height ⁻¹' Icc (T n) (2*T n)
  let G (n : ℕ) := insert 0 ((fun x=>|f x|) '' U n)
  let b (n : ℕ) := sSup (G n)
  have Uc (n : ℕ) : IsCompact (U n) := by
    have c : 2≤2*T n := by
      have N : 0≤(n:ℝ) := Nat.cast_nonneg n
      unfold T actualC30RSpinCutoffScale
      linarith only [N]
    have D0 : IsCompact {x | D.height x≤2*T n} := by
      rw [D.height_actual_sublevel _ c]
      exact D.core _ c
    exact D0.of_isClosed_subset (isClosed_Icc.preimage D.height_smooth.continuous) (fun _ h=>h.2)
  have Gc (n : ℕ) : IsCompact (G n) := ((Uc n).image fc.abs).insert 0
  have Z (n : ℕ) : 0∈G n := mem_insert _ _
  have B₀ (n : ℕ) : 0≤b n := le_csSup (Gc n).bddAbove (Z n)
  refine ⟨b,B₀,?_,fun n x hx=>le_csSup (Gc n).bddAbove (mem_insert_of_mem _ ⟨x,hx,rfl⟩)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨R,H⟩ := D.actual_same_endwise_tail_bound_at_height f perEnd (ε/2) (by positivity)
  filter_upwards [actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop R] with n hn
  have B : b n≤ε/2 := by
    apply csSup_le ⟨0,Z n⟩
    intro v hv
    rcases mem_insert_iff.mp hv with rfl|hv
    · positivity
    · obtain ⟨x,hx,rfl⟩ := hv
      exact H x (hn.trans hx.1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (B₀ n)]
  linarith only [B,e]

theorem actual_paired_boundary_from_real_endwise_cancellations
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (V : ℝ) (endVolume : ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (perEnd : ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
      |actualPhysicalPairedCutoffBoundary W J K D.height x|≤ε) :
    Tendsto (fun n=>∫ x,actualPhysicalPairedCutoffBoundary W J K (D.markedCutoff n) x ∂A.volume)
      atTop (𝓝 0) := by
  let : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have hs : restActualSpatialWrittenSmooth A D.height := compatible _ D.height_smooth
  have cf : Continuous (actualPhysicalPairedCutoffBoundary W J K D.height) :=
    (W.actual_cutoffDerivativePairing_continuous _ hs).sub
      ((J.pairing_continuous _ hs).add (K.pairing_continuous _ hs))
  obtain ⟨V',VN,Vb⟩ := D.actual_unit_height_slabs_of_same_marked_ends A.volume V endVolume
  obtain ⟨b,B₀,L,B⟩ := D.actual_tail_annular_bound_from_each_real_end _ cf perEnd
  exact actual_marked_paired_boundary_annulus_limit D W J K compatible V' VN Vb b B₀ L B

#print axioms ActualSpinEndHeightCover.actual_same_endwise_tail_bound_at_height
#print axioms ActualSpinEndHeightCover.actual_tail_annular_bound_from_each_real_end
#print axioms actual_paired_boundary_from_real_endwise_cancellations
end
end EMClassification.Tod3.SpinEnd