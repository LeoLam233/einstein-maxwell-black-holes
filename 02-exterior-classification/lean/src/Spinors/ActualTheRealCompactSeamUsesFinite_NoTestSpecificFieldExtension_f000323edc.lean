import integration_tod3.SpinActualEveryTrueInteriorChartOfTheUnreflectedHalfComputesWeakSwitchedStokesFromItsOwnTwoSmoothBranchesAndTheActualPhysicalVolume
import integration_tod3.SpinActualContinuousInwardFirstJetTracesOnEachTrueCompactFaceBandSupplyTheUniformTestedBulkMajorant

/-! A compact seam can be covered by original ambient metric charts
centred at the seam. An arbitrary assigned family of interior-centred
charts need not reach it. In these crossing charts we read Maxwell
only at inward points, with continuous one-sided traces on the closed
band; the globally smooth test contributes its own genuine first jet. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak RestHarmonic
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_cutoff_density_reads_the_native_jet_even_when_the_chart_is_centred_on_the_seam
    (c d : M→ℝ) (j : M→SpaceModel) (cs : restActualSpatialWrittenSmooth A c)
    (p x : M) (xp : x∈(A.chart p).source)
    (a b : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (hd : d x=actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x))
    (hj : ∀ i,((fderiv ℝ (A.transition x p) (A.chart x x)) (j x)) i=
      actualNativeSwitchVector a b E J (A.chart p x) i) :
    actualPiecewiseSwitchedWeightedAt (A:=A) d j c x=
      actual_native_switch_cutoff_read (A.metric p) a b (c ∘ (A.chart p).symm) E J (A.chart p x) := by
  let e := A.chart p
  let k := A.chart x
  let y := k x
  let z := e x
  let U := c ∘ e.symm
  let T := A.transition x p
  let v := fderiv ℝ T y (j x)
  have xk : x∈k.source := A.memSource x
  have read : T y=z := A.transition_reads xk
  have zt : z∈e.target := e.map_source xp
  have ud : DifferentiableAt ℝ U z := (((cs p) z zt).contDiffAt (e.open_target.mem_nhds zt)).differentiableAt (by simp)
  have Td : DifferentiableAt ℝ T y := A.transitionDiff x p x ⟨xk,xp⟩
  have germ : U ∘ T=ᶠ[𝓝 y]c ∘ k.symm := by
    apply (actual_spatialAtlas_local_written_overlap A x p x ⟨xk,xp⟩).mono
    intro t ht
    change c (e.symm (e (k.symm t)))=c (k.symm t)
    rw [e.left_inv ht.2.2]
  have cp : (fderiv ℝ (c ∘ k.symm) y) (j x)=(fderiv ℝ U z) v := by
    rw [←germ.fderiv_eq,fderiv_comp _ (read.symm ▸ ud) Td,ContinuousLinearMap.comp_apply,read]
  have av : (fderiv ℝ U z) v=dot (normCutSpatialPartial U z) (actualNativeSwitchVector a b E J z) := by
    rw [actual_native_spin_dot_as_sum]
    nth_rw 1 [←sum_smul_endUnitAxis v]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show v i=actualNativeSwitchVector a b E J z i from hj i]
    exact mul_comm _ _
  have cv : U z=c x := congrArg c (e.left_inv xp)
  change c x*d x+(fderiv ℝ (c ∘ k.symm) y) (j x)=
    U z*actualNativeSwitchIntrinsicDensity (A.metric p) a b E J z+_
  rw [cv,hd,cp,av]

/-- The only data here are one-sided chart traces. The cutoff is not
part of the structure, and the datum has no interpretation as a
Maxwell field on the second physical half. -/
structure ActualOriginalCompactInwardChartTraces (A : ActualSpatialMetricAtlas M)
    (d : M→ℝ) (j : M→SpaceModel) (p : M) where
  band : Set M
  closedBand : Set SpaceModel
  compact : IsCompact closedBand
  chart : closedBand⊆(A.chart p).target
  inwardRead : ∀ x∈band,x∈(A.chart p).source ∧ A.chart p x∈closedBand
  a : SpaceModel→ℝ
  b : SpaceModel→ℝ
  E : SpaceModel→Tangent
  J : SpaceModel→Tangent
  da : Ix3→SpaceModel→ℝ
  db : Ix3→SpaceModel→ℝ
  divE : SpaceModel→ℝ
  divJ : SpaceModel→ℝ
  cA : ContinuousOn a closedBand
  cB : ContinuousOn b closedBand
  cE : ∀ i,ContinuousOn (fun y=>E y i) closedBand
  cJ : ∀ i,ContinuousOn (fun y=>J y i) closedBand
  cDa : ∀ i,ContinuousOn (da i) closedBand
  cDb : ∀ i,ContinuousOn (db i) closedBand
  cDivE : ContinuousOn divE closedBand
  cDivJ : ContinuousOn divJ closedBand
  dRead : ∀ x∈band,d x=actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x)
  jRead : ∀ x∈band,∀ i,((fderiv ℝ (A.transition x p) (A.chart x x)) (j x)) i=
    actualNativeSwitchVector a b E J (A.chart p x) i
  jetRead : ∀ x∈band,∀ i,da i (A.chart p x)=normCutSpatialPartial a (A.chart p x) i ∧
    db i (A.chart p x)=normCutSpatialPartial b (A.chart p x) i
  divergenceRead : ∀ x∈band,
    divE (A.chart p x)=actualHorizontalIntrinsicDivergence (A.metric p) E (A.chart p x) ∧
    divJ (A.chart p x)=actualHorizontalIntrinsicDivergence (A.metric p) J (A.chart p x)

theorem ActualOriginalCompactInwardChartTraces.actual_tested_bulk_bound_in_the_crossing_chart
    {d : M→ℝ} {j : M→SpaceModel} {p : M}
    (B : ActualOriginalCompactInwardChartTraces A d j p)
    (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) :
    ∃ K : ℝ,0≤K ∧ ∀ x∈B.band,|actualPiecewiseSwitchedWeightedAt (A:=A) d j c x|≤K := by
  let e := A.chart p
  let u := c ∘ e.symm
  let q : Fin 5→SpaceModel→ℝ := ![B.a,B.b,u,B.divE,B.divJ]
  let g : Fin 5→Ix3→SpaceModel→ℝ := ![B.da,B.db,fun i y=>normCutSpatialPartial u y i,
    fun i y=>B.E y i,fun i y=>B.J y i]
  have H (i : Ix3) : ContinuousOn (fun y=>normCutSpatialPartial u y i) B.closedBand :=
    ((((cs p).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞)).clm_apply
      (g:=fun _=>endUnitAxis i) contDiffOn_const).continuousOn).mono B.chart
  have qc (i : Fin 5) : ContinuousOn (q i) B.closedBand := by
    fin_cases i
    · exact B.cA
    · exact B.cB
    · exact (cs p).continuousOn.mono B.chart
    · exact B.cDivE
    · exact B.cDivJ
  have gc (i : Fin 5×Ix3) : ContinuousOn (g i.1 i.2) B.closedBand := by
    obtain ⟨m,i⟩ := i
    fin_cases m
    · exact B.cDa i
    · exact B.cDb i
    · exact H i
    · exact B.cE i
    · exact B.cJ i
  obtain ⟨K,K₀,C⟩ := actual_spin_the_compact_inward_jet_traces_supply_the_tested_bulk_bound_without_continuity_of_the_switch_divergence
    B.closedBand (e '' B.band) B.compact
    (fun _ h=>by obtain ⟨x,hx,rfl⟩ := h;exact (B.inwardRead x hx).2)
    (A.metric p) B.a B.b u B.E B.J q (fun i=>g i.1 i.2) qc gc
    (fun _ h=>by
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨rfl,rfl,rfl,(B.divergenceRead x hx).1,(B.divergenceRead x hx).2⟩)
    (fun _ h i=>by
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨(B.jetRead x hx i).1,(B.jetRead x hx i).2,rfl,rfl,rfl⟩)
  refine ⟨K,K₀,fun x hx=>?_⟩
  rw [actual_spin_the_cutoff_density_reads_the_native_jet_even_when_the_chart_is_centred_on_the_seam c d j cs
    p x (B.inwardRead x hx).1 B.a B.b B.E B.J (B.dRead x hx) (B.jRead x hx)]
  exact C (e x) ⟨x,hx,rfl⟩

theorem actual_spin_the_one_finite_real_seam_cover_supplies_uniform_local_bulk_bounds_for_every_actual_compact_test
    {L : Type*} [Fintype L] (U : Set M) (s d : M→ℝ) (j : M→SpaceModel)
    (p : L→M) (B : ∀ i,ActualOriginalCompactInwardChartTraces A d j (p i))
    (covers : ∀ x∈U,s x≤2→∃ i,x∈(B i).band) :
    ∀ c,restActualSpatialWrittenSmooth A c→
      ∃ K : ℝ,0≤K ∧ ∀ x∈tsupport c,x∈U→s x≤2→
        |actualPiecewiseSwitchedWeightedAt (A:=A) d j c x|≤K := by
  intro c cs
  let S := {x : M | x∈U ∧ s x≤2}
  obtain ⟨K,K₀,H⟩ := actual_spin_a_finite_cover_of_inward_bands_pays_one_real_bulk_bound_for_the_same_physical_test
    S (fun i=>(B i).band) (actualPiecewiseSwitchedWeightedAt (A:=A) d j c)
    (fun x h=>covers x h.1 h.2) (fun i=>(B i).actual_tested_bulk_bound_in_the_crossing_chart c cs)
  exact ⟨K,K₀,fun x _ hx hs=>H x ⟨hx,hs⟩⟩

#print axioms actual_spin_the_cutoff_density_reads_the_native_jet_even_when_the_chart_is_centred_on_the_seam
#print axioms ActualOriginalCompactInwardChartTraces.actual_tested_bulk_bound_in_the_crossing_chart
#print axioms actual_spin_the_one_finite_real_seam_cover_supplies_uniform_local_bulk_bounds_for_every_actual_compact_test
end
end EMClassification.Tod3.SwitchedFlux
