
import C30RSeatSpin.OriginalPhysicalOneFiniteFamilyOfActualAngularWindowsCoversEveryUnitSlabOfTheSameNormalizedDegenerateEndR4
import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd
import C30RSeatSpin.OriginalPhysicalTheSameCompactPositiveCylindricalLimitPaysUniformBoundsForTheActualScaledMetricAndItsInverseR4

/-! Integrate the true induced metric, not a new product metric on the
cylinder. Once the actual final scaled section converges to its positive
cylindrical model, a finite family of its own original angles gives one
uniform physical volume bound for all late unit slabs and one inverse
metric price on all their windows. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix MeasureTheory Tod4 SpinClifford RestHarmonic
open StationaryRicci ChartCovariance Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E)
local notation "KM" => RModel.prod PC
variable {Q M C : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
  [IsManifold CutModel ∞ Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold PC ∞ C] [CompactSpace C]
  {D : Set M}

theorem the_same_actual_alpha_collar_supplies_its_open_logarithm_measure_and_inverse_metric_on_every_late_physical_window
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A D) (g : MetricField M)
    (cF : ∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (gram : ∀p y,y∈(A.chart p).target→A.metric p y=P.nativeForm g p y)
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (kt : k.target=Ioi b×ˢ(univ:Set C))
    (kf : ContMDiffOn CutModel KM ∞ k k.source) (ki : ContMDiffOn KM CutModel ∞ k.symm k.target) :
    ∃ (I : Finset C) (K : ↥I→Set E) (e : ℝ→↥I→OpenPartialHomeomorph Q SpaceModel),
      let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
      let h := fun s i=>restMassActualNativeSpatialSectionPull (P.lift ∘ (e s i).symm) g
      (∀i,IsCompact (W i) ∧ IsCompact (K i)) ∧
      (∀s>b,
        (∀i,(e s i).source={q | q∈k.source ∧ (k q).2∈(chartAt E i.val).source} ∧
          ContMDiffOn CutModel CutModel ∞ (e s i) (e s i).source ∧
          ContMDiffOn CutModel CutModel ∞ (e s i).symm (e s i).target ∧ W i⊆(e s i).target ∧
          (∀y∈(e s i).target,(k ((e s i).symm y)).1= -Real.log (Real.exp (-s)*y 0))) ∧
        (∀q∈k.source,(k q).1∈Icc s (s+1)→∃i,q∈(e s i).source ∧ e s i q∈W i)) ∧
      ∀ g₀ : ↥I→SpatialCov2,
        (∀i,ContinuousOn (g₀ i) (W i)) →
        (∀i,∀z∈W i,0<(g₀ i z).det) →
        (∀i,TendstoUniformlyOn (fun s:ℝ=>h s i) (g₀ i) atTop (W i)) →
        ∃ V B R : ℝ,0≤V ∧ 0<B ∧ b<R ∧
          ∀s≥R,A.volume {q | q∈k.source ∧ (k q).1∈Icc s (s+1)}≤ENNReal.ofReal V ∧
            ∀i,∀z∈W i,0<(h s i z).det ∧ (∀a c,|h s i z a c|≤B ∧ |(h s i z)⁻¹ a c|≤B) := by
  classical
  obtain ⟨I,K,K₁,full⟩ :=
    one_finite_family_of_native_angular_windows_covers_the_scaled_end_with_its_original_logarithm_on_every_entire_open_room
      k b kt kf ki
  let W := fun i : ↥I=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
  have first : b<b+1 := by linarith
  let e (s : ℝ) : ↥I→OpenPartialHomeomorph Q SpaceModel :=
    if hs:b<s then (full s hs).choose else (full (b+1) first).choose
  have chosen (s : ℝ) (hs:b<s) : e s=(full s hs).choose := dite_eq_left hs
  let h := fun s i=>restMassActualNativeSpatialSectionPull (P.lift ∘ (e s i).symm) g
  have Wc (i : ↥I) : IsCompact (W i) := ((full (b+1) first).choose_spec.1 i).2.2.2.1
  refine ⟨I,K,e,fun i=>⟨Wc i,(K₁ i).1⟩,?_,?_⟩
  · intro s hs
    rw [chosen s hs]
    have book := (full s hs).choose_spec
    refine ⟨?_,book.2⟩
    intro i
    have spec := book.1 i
    exact ⟨spec.1,spec.2.1,spec.2.2.1,spec.2.2.2.2.2.1,
      fun y hy=>(spec.2.2.2.2.2.2.1 y hy).2⟩
  · intro g₀ c₀ p₀ L
    choose J d Jp dp caps using (fun i : ↥I=>
      the_same_actual_compact_positive_cylinder_limit_supplies_uniform_original_metric_and_inverse_slots_on_every_late_scaled_window
        (W i) (Wc i) atTop (fun s:ℝ=>h s i) (g₀ i) (c₀ i) (p₀ i) (L i))
    have combined := Filter.eventually_all.2 caps
    obtain ⟨T,late⟩ := eventually_atTop.mp combined
    let R := max T (b+1)
    have Rb : b<R := first.trans_le (le_max_right _ _)
    let B := 1+∑i : ↥I,J i
    have Bp : 0<B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>(Jp i).le))
    have Jle (i : ↥I) : J i≤B :=
      (Finset.single_le_sum (f:=J) (fun j _=>(Jp j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    let G := ∑i : ↥I,Real.sqrt (6*(J i)^3)
    have Gle (i : ↥I) : Real.sqrt (6*(J i)^3)≤G :=
      Finset.single_le_sum (f:=fun j=>Real.sqrt (6*(J j)^3)) (fun j _=>Real.sqrt_nonneg _) (Finset.mem_univ i)
    let μ : Measure E := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let V := (∑i : ↥I,ENNReal.ofReal G*ENNReal.ofReal (1-Real.exp (-1))*μ (K i)).toReal
    refine ⟨V,B,R,ENNReal.toReal_nonneg,Bp,Rb,?_⟩
    intro s hs
    have sb : b<s := Rb.trans_le hs
    have st : T≤s := (le_max_left _ _).trans hs
    have spec := (full s sb).choose_spec
    rw [←chosen s sb] at spec
    let Wsub := {q : Q | q∈k.source ∧ (k q).1∈Icc s (s+1)}
    have book (i : ↥I) (p x : Q) (hx : x∈(e s i).source∩(A.chart p).source) :
        DifferentiableAt ℝ (A.chart p ∘ (e s i).symm) (e s i x) ∧
        h s i (e s i x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ (e s i).symm) (e s i x) := by
      obtain ⟨S,H,_⟩ := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
        P (e s i) p x hx.1 hx.2 (spec.1 i).2.2.1 (cF p)
      refine ⟨S.differentiableAt (by simp),?_⟩
      have H₀ := H g
      let c := A.chart p
      let z := e s i x
      let F := c ∘ (e s i).symm
      let L := actualSpatialTransferMatrix (fderiv ℝ F z)
      have same : F z=c x := congrArg (c:Q→SpaceModel) ((e s i).left_inv hx.1)
      change h s i z=L.transpose*P.nativeForm g p (c x)*L at H₀
      change h s i z=L.transpose*A.metric p (F z)*L
      rw [same,gram p (c x) (c.map_source hx.2)]
      exact H₀
    have cap (i : ↥I) (z : SpaceModel) (hz : z∈W i) : actualHorizontalChartDensity (h s i) z≤G :=
      (late s st i z hz).2.2.trans (Gle i)
    have volume := (the_original_Gauss_volume_of_the_actual_unit_log_slab_is_paid_by_its_finitely_many_genuine_scaled_end_rooms
      A (fun q=>(k q).1) Wsub s (fun _ hq=>hq.2) (e s) (fun _=>Classical.choice (inferInstance:Nonempty Q))
      (h s) (fun i p x hx=>(book i p x hx).1) (fun i p x hx=>(book i p x hx).2)
      W (fun i=>(spec.1 i).2.2.2.2.1) (fun i=>(spec.1 i).2.2.2.2.2.1) K (fun i=>(K₁ i).1)
      (fun i z hz=>((spec.1 i).2.2.2.2.2.2.2 z hz).1)
      (fun i z hz=>(Real.exp_pos _).trans_le ((spec.1 i).2.2.2.2.2.2.2 z hz).2.1)
      (fun i z hz=>((spec.1 i).2.2.2.2.2.2.2 z hz).2.2.2.2)
      (fun q hq=>spec.2 q hq.1 hq.2) G cap).2
    exact ⟨volume,fun i z hz=>⟨(dp i).trans_le (late s st i z hz).1,
      fun a c=>⟨((late s st i z hz).2.1 a c).1.trans (Jle i),
        ((late s st i z hz).2.1 a c).2.trans (Jle i)⟩⟩⟩
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_actual_alpha_collar_supplies_its_open_logarithm_measure_and_inverse_metric_on_every_late_physical_window
