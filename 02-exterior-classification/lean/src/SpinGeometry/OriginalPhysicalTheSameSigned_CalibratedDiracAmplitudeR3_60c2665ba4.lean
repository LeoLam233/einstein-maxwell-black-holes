import C30RSeatSpin.OriginalADMGrowth

/-! The amplitude used by the growing Dirac sequence comes from the
very same normalized ADM optical height. An actual Hodge reflection is
represented by the prescribed norm-preserving linear map, not by a
different potential. The smooth positive global extension has identical
germs on the original marked tail and the same mass calibration on all
native moving spheres. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S X I : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace X] [ChartedSpace SpaceModel X] [Fintype I]

set_option maxHeartbeats 10000000 in
theorem the_actual_marked_dirac_end_and_its_original_signed_harmonic_chart_supply_a_global_positive_amplitude_and_all_its_physical_mass_calibrations
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (O : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<O.sameADMMass) (D : ActualSpinEndHeightCover X I)
    (A : ActualSpatialMetricAtlas X) (i : I) (x₀ : X)
    (tail : D.tail i⊆(A.chart x₀).source)
    (forward : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart x₀) (A.chart x₀).source)
    (backward : ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart x₀).symm (A.chart x₀).target)
    (W : SpaceModel≃L[ℝ]SpaceModel) (normW : ∀y,‖W y‖=‖y‖)
    (rad : ∀ᶠ x in D.markedEndFilter i,‖A.chart x₀ x‖=Real.exp (D.height x))
    (R : ℝ) (outer : ∀ y : SpaceModel,R≤‖y‖→y∈(A.chart x₀).target ∧
      (A.chart x₀).symm y∈D.tail i ∧ D.depth i ((A.chart x₀).symm y)=Real.log ‖y‖) :
    let e := A.chart x₀
    let L₀ := trueOuterErnstLapse H τ O ∘ W
    ∃ Λ : X→ℝ,ContMDiff CutModel RModel ∞ Λ ∧ (∀x,0<Λ x) ∧
      ContDiffOn ℝ ∞ (Λ ∘ e.symm) e.target ∧
      (∀ᶠ x in D.markedEndFilter i,(Λ ∘ e.symm)=ᶠ[𝓝 (e x)] L₀) ∧
      (∀ y : ℝ→SpaceModel,(∀ᶠ r in atTop,‖y r‖=r)→
        Tendsto (fun r=>Λ (e.symm (y r))/r) atTop (𝓝 O.sameADMMass⁻¹)) := by
  intro e L₀
  obtain ⟨R₀,_,localPos⟩ := original_nonzero_positive_ernst_tail H τ O mp
  obtain ⟨c,read⟩ := (D.eventually_on_same_marked_end i _).mp rad
  let b := max (max c 2) R₀
  have reg (x : X) (hx : x∈D.tail i) (deep : b<D.depth i x) :
      0<L₀ (e x) ∧ ContMDiffAt CutModel RModel ∞ (L₀ ∘ e) x := by
    have d2 : 2≤D.depth i x := ((le_max_right c 2).trans (le_max_left _ _)).trans deep.le
    have cd : c≤D.depth i x := ((le_max_left c 2).trans (le_max_left _ _)).trans deep.le
    have hR : R₀≤D.depth i x := (le_max_right (max c 2) R₀).trans deep.le
    have eq : ‖W (e x)‖=Real.exp (D.depth i x) := by
      rw [normW,read x hx cd,D.height_on_end i hx,actual_spin_depth_profile_far _ d2]
    have far : R₀≤‖W (e x)‖ := by rw [eq];linarith only [hR,Real.add_one_le_exp (D.depth i x)]
    have h := localPos (W (e x)) far
    have sw : ContDiffAt ℝ ∞ L₀ (e x) := h.2.comp (e x) W.toContinuousLinearMap.contDiff.contDiffAt
    have xs : x∈e.source := tail hx
    exact ⟨h.1,sw.contMDiffAt.comp x (forward.contMDiffAt (e.open_source.mem_nhds xs))⟩
  obtain ⟨Λ,T,_,_,sm,positive,same,_⟩ := extend_actual_positive_end_germ D i b (L₀ ∘ e) reg
  have Λsmooth : ContDiffOn ℝ ∞ (Λ ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn backward)
  have ds (v : ℝ) : ∀ᶠ x in D.markedEndFilter i,x∈D.tail i ∧ v<D.depth i x :=
    (D.eventually_on_same_marked_end i _).2 ⟨v+1,fun x hx h=>⟨hx,(lt_add_one _).trans_le h⟩⟩
  have germ (x : X) (hx : x∈D.tail i) (high : T<D.depth i x) :
      (Λ ∘ e.symm)=ᶠ[𝓝 (e x)] L₀ := by
    have xs : x∈e.source := tail hx
    have xt : e x∈e.target := e.map_source xs
    have ce := (e.continuousAt_symm xt).tendsto
    rw [e.left_inv xs] at ce
    filter_upwards [ce.eventually (same x hx high),e.open_target.mem_nhds xt] with y read hy
    change Λ (e.symm y)=L₀ (e (e.symm y)) at read
    rwa [e.right_inv hy] at read
  refine ⟨Λ,sm,positive,Λsmooth,(ds T).mono (fun x h=>germ x h.1 h.2),?_⟩
  intro y radY
  have far : Tendsto (fun r:ℝ=>‖y r‖) atTop atTop :=
    tendsto_id.congr' (radY.mono (fun _ hr=>hr.symm))
  have phys : Tendsto (fun r:ℝ=>‖W (y r)‖) atTop atTop := by simpa only [normW] using far
  have asym := original_measured_lapse_calibration H τ O mp (fun r:ℝ=>W (y r)) phys
  apply asym.congr'
  filter_upwards [radY,far.eventually_ge_atTop R,far.eventually_ge_atTop (Real.exp (T+1))] with r rr out late
  obtain ⟨yt,hi,depth⟩ := outer (y r) out
  have lr : T+1≤Real.log ‖y r‖ := by
    have tr := Real.log_le_log (Real.exp_pos (T+1)) late
    rwa [Real.log_exp] at tr
  have td : T<D.depth i (e.symm (y r)) := by rw [depth];linarith only [lr]
  have q := (same (e.symm (y r)) hi td).eq_of_nhds
  change Λ (e.symm (y r))=L₀ (e (e.symm (y r))) at q
  rw [e.right_inv yt] at q
  rw [q,normW,rr]
  rfl

#print axioms the_actual_marked_dirac_end_and_its_original_signed_harmonic_chart_supply_a_global_positive_amplitude_and_all_its_physical_mass_calibrations
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
